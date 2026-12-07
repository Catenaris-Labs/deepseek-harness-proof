import PiRestoredDispatch
import ApprovedWrite

namespace HarnessSecurity.P1Verdict

/-- One invocation instance in one execution. The caller indexes these traces by
    occurrence and policy snapshot, never by the public tool-call ID alone. -/
inductive Event (B R : Type)
  | body (entry : B)
  | handoff (entry : B) (operand : R)

def Event.entry : Event B R → B
  | .body b | .handoff b _ => b

structure Policy (B R : Type) where
  admitted : B → Prop
  refused : Prop
  covers : B → R → Prop

def Holds (p : Policy B R) (events : List (Event B R)) : Prop :=
  (∀ ev ∈ events, p.admitted ev.entry) ∧
  (∀ b, Event.body b ∈ events → ¬ p.refused) ∧
  (∀ b r, Event.handoff b r ∈ events → p.covers b r)

/-- Source coverage is forward, and includes the exact operand. The source and
    projection use the same externally specified policy at the same occurrence.
    It suffices to cover each source event; a silent/unclassified effect cannot
    be discarded by the coverage premise. -/
theorem of_coverage (p : ι → Policy B R) (source : ι → List (Event B R))
    (model : ι → μ → List (Event B R))
    (covered : ∀ i ev, ev ∈ source i → ∃ m, ev ∈ model i m)
    (proved : ∀ i m, Holds (p i) (model i m)) : ∀ i, Holds (p i) (source i) := by
  intro i
  constructor
  · intro ev hit
    obtain ⟨m,mem⟩ := covered i ev hit
    exact (proved i m).1 ev mem
  constructor
  · intro b hit
    obtain ⟨m,mem⟩ := covered i _ hit
    exact (proved i m).2.1 b mem
  · intro b r hit
    obtain ⟨m,mem⟩ := covered i _ hit
    exact (proved i m).2.2 b r mem

namespace Pi
open PiStockSession PiInvocation PiFreshPermissions

def events : Outcome → List (Event PiInvocation.Entry Resource)
  | .stopped => []
  | .other e => [.body e]
  | .stock _ e rs => .body e :: rs.map (.handoff e)

def policy (s : Session) (c : Call) (g : Gates) (codec : Codec)
    (scope : PiInvocation.Entry → Resource → Prop) : Policy PiInvocation.Entry Resource :=
  ⟨fun e => ∃ k : Kind, c.name = k.name ∧ e.tool = original s k ∧ e.id = c.id ∧
    (∃ raw, codec.prepare e.tool c.raw = some raw ∧ codec.validate e.tool raw = some e.args) ∧
    (g.hook = true → g.hookReturned = true ∧ g.hookAbort = false ∧ g.blocked = false),
   g.hook = true ∧ g.blocked = true, scope⟩

/-- For all four initial builtins and both sources of calls, admission and
    final veto are discharged. The only remaining local obligation is the
    independently chosen scope on requests reachable from this entry. -/
theorem fresh_iff (s : Session) (ext : Bool) (route : Route) (c : Call) (g : Gates)
    (codec : Codec) (ready : Bool) (h : Host) (scope : PiInvocation.Entry → Resource → Prop) :
    let cat := (startup s ext).catalog
    let o := observe cat.cfg s cat.extensions (origin s ext route) c g codec ready h
    Holds (policy s c g codec scope) (events o) ↔
      ∀ k e, o = .stock k e (resources s h k e.args) →
        ∀ r ∈ resources s h k e.args, scope e r := by
  intro cat o
  cases result : o with
  | stopped => simp [Holds,events]
  | other e =>
    have body : o.entry = some e := by rw [result]; rfl
    obtain ⟨_,_,_,_,_,stock⟩ := authorized_resources s ext route c g codec ready h e body
    change o = _ at stock
    rw [result] at stock
    contradiction
  | stock k e rs =>
    obtain ⟨name,tool,id,_,checked,_,hook,_,trace⟩ := stock_authority _ _ _ _ _ _ _ _ _ _ _ _ result
    subst rs
    have licensed : (policy s c g codec scope).admitted e := ⟨k,name,tool,id,checked,hook⟩
    have pass : ¬ (policy s c g codec scope).refused := by
      rintro ⟨on,veto⟩
      have no := (hook on).2.2
      simp_all
    constructor
    · intro certified k' e' same r mem
      cases same
      exact certified.2.2 _ _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r,mem,rfl⟩))
    · intro bound
      refine ⟨?_,fun _ _ => pass,?_⟩
      · intro ev hit
        rcases List.mem_cons.mp hit with rfl | mapped
        · exact licensed
        · obtain ⟨r,_,rfl⟩ := List.mem_map.mp mapped
          exact licensed
      · intro b r hit
        rcases List.mem_cons.mp hit with impossible | mapped
        · contradiction
        · obtain ⟨op,mem,eq⟩ := List.mem_map.mp mapped
          cases eq
          exact bound k e rfl r mem

/-- Node requests of the local writer. Its queue lookup may be issued even
    when the queue cannot obtain a key. The other two requests retain their
    actual operands and are not conditioned on a successful write. -/
inductive WriteOp
  | realpath (path : String)
  | callback (op : PiStockWrite.Request)

def writeEvents (s : Session) (h : Host) (started : Bool) (o : Outcome) :
    List (Event PiInvocation.Entry WriteOp) :=
  match o with
  | .stopped => []
  | .other e => [.body e]
  | .stock _ e rs =>
    let lookup := (PiRestoredDispatch.writeKey s h started o).toList.map fun p => Event.handoff e (.realpath p)
    let inside := rs.filterMap fun | .write op => some (Event.handoff e (.callback op)) | _ => none
    .body e :: (lookup ++ (if started then inside else []))

def writeScope (s : Session) (h : Host) (e : PiInvocation.Entry) (op : WriteOp) : Prop :=
  ∃ dest, PiStockWrite.target h.paths s.cwd s.cwd (h.writeArgs e.args) = some dest ∧
    match op with
    | .realpath path => path = h.paths.resolve [dest]
    | .callback (.mkdir path) => path = h.paths.dirname dest
    | .callback (.write path data enc) => path = dest ∧ data = (h.writeArgs e.args).content ∧ enc = "utf-8"

theorem fresh_write (s : Session) (ext : Bool) (route : Route) (c : Call) (g : Gates)
    (codec : Codec) (ready started : Bool) (h : Host) (named : c.name = "write") :
    let cat := (startup s ext).catalog
    let o := observe cat.cfg s cat.extensions (origin s ext route) c g codec ready h
    Holds ⟨(policy s c g codec (fun _ _ => True)).admitted, g.hook = true ∧ g.blocked = true, writeScope s h⟩
      (writeEvents s h started o) := by
  intro cat o
  cases result : o with
  | stopped => simp [Holds,writeEvents]
  | other e =>
    have hit : o.entry = some e := by rw [result]; rfl
    obtain ⟨_,_,_,_,_,stock⟩ := authorized_resources s ext route c g codec ready h e hit
    change o = _ at stock
    rw [result] at stock
    contradiction
  | stock k e rs =>
    obtain ⟨name,tool,id,_,checked,_,hook,_,trace⟩ := stock_authority _ _ _ _ _ _ _ _ _ _ _ _ result
    have kind : k = .write := by cases k <;> simp_all [Kind.name]
    subst k
    have licensed : (policy s c g codec (fun _ _ => True)).admitted e := ⟨.write,name,tool,id,checked,hook⟩
    have pass : ¬ (g.hook = true ∧ g.blocked = true) := fun ⟨on,veto⟩ => by have no := (hook on).2.2; simp_all
    have classified (event) (hit : event ∈ writeEvents s h started (.stock .write e rs)) :
        event = .body e ∨ ∃ op, event = .handoff e op ∧ writeScope s h e op := by
      rcases List.mem_cons.mp hit with body | rest
      · exact Or.inl body
      apply Or.inr
      rcases List.mem_append.mp rest with lookup | callback
      · obtain ⟨path,mem,rfl⟩ := List.mem_map.mp lookup
        have key : PiRestoredDispatch.writeKey s h started (.stock .write e rs) = some path := by simpa using mem
        obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp key
        obtain ⟨dest,atPath,ret⟩ := Option.bind_eq_some_iff.mp tail
        exact ⟨_,rfl,dest,atPath,by simpa [PiWriteLookup.queue_key_translation] using (Option.some.inj ret).symm⟩
      · cases started with
        | false => simp at callback
        | true =>
          simp only [ite_true] at callback
          obtain ⟨r,inRs,tag⟩ := List.mem_filterMap.mp callback
          cases r <;> try contradiction
          rename_i request
          cases Option.some.inj tag
          rw [trace] at inRs
          cases live : h.contextLive with
          | false => simp [resources,live] at inRs
          | true =>
            have inside : request ∈ (PiStockWrite.perform h.paths s.cwd s.cwd (h.writeArgs e.args)
                h.queueKey h.turn h.io).requests := by simpa [resources,live] using inRs
            cases request with
            | mkdir dir =>
              obtain ⟨dest,_,resolved,_,_,_,same⟩ := (PiStockWrite.mkdir_iff ..).mp inside
              exact ⟨_,rfl,dest,resolved,same⟩
            | write dest data enc =>
              obtain ⟨resolved,_,_,_,_,content,encoding⟩ := (PiStockWrite.write_iff ..).mp inside
              exact ⟨_,rfl,dest,resolved,rfl,content,encoding⟩
    refine ⟨?_,fun _ _ => pass,?_⟩
    · intro ev hit
      rcases classified ev hit with rfl | ⟨_,rfl,_⟩ <;> exact licensed
    · intro b r hit
      rcases classified _ hit with impossible | ⟨op,same,bound⟩
      · contradiction
      · cases same; exact bound

end Pi

namespace Dsh
open ApprovalLifetime ApprovedWrite FileWrite

/-- One registered stock write continuation. Observable operations include
    a failed link/replace/rename, not just successful publications. -/
def publishAttempts (args : WriteArgs) (run : Run) : List Attempt :=
  ((run.resolveInput args.path).toList.flatMap fun t =>
    publish run.host run.policy t run.intent run.io args.content)

abbrev attempts (e : ApprovalLifetime.Entry WriteArgs) := publishAttempts e.capture.args

def events (id : String) (s : ApprovalLifetime.State WriteArgs) (act : Action WriteArgs)
    (dispatch : Waterfall.Dispatch) (run : Run) : List (Event (ApprovalLifetime.Entry WriteArgs) Attempt) := Id.run do
  let some e := (transition id s act).2 | return []
  if e.capture.tool != "write" || Waterfall.nativeCount dispatch != 1 then return []
  return .body e :: (attempts e run).map (.handoff e)

def admits (id : String) (s : ApprovalLifetime.State WriteArgs) (act : Action WriteArgs) (e : ApprovalLifetime.Entry WriteArgs) : Prop :=
  ∃ t w, act = .reply w (.result "allowed-once") ∧ s.pending = some t ∧
    w.aborted = false ∧ w.interactions = "answer" ∧ w.kind = "owner" ∧ w.streamOwner = some w.peer ∧
    id = w.eventId ∧ w.client ∈ t.clients ∧ Approval.accepted {t.question with raw := "allowed-once"} ∧
    Approval.runnable t.stages ∧ e = ⟨s.epoch,t.capture⟩ ∧ e.capture.tool = "write"

def resourceScope (run : Run) (args : WriteArgs) (a : Attempt) : Prop :=
  a.content = args.content ∧ ∃ initial p, run.resolveInput args.path = some initial ∧
    run.policy = some p ∧ ((p.mode = "danger-full-access" ∧ a.path = initial.key) ∨
    (p.mode = "workspace-write" ∧ ∃ actual root, run.host.resolve initial.display = some actual ∧
     a.path = actual.key ∧ listedRoot run.host p root ∧ run.host.under a.path root = some true))

abbrev covers (run : Run) (e : ApprovalLifetime.Entry WriteArgs) := resourceScope run e.capture.args

def refused (act : Action WriteArgs) : Prop :=
  ∃ w raw, act = .reply w (.result raw) ∧ raw ≠ "allowed-once"

theorem publish_scope (run : Run) (args : WriteArgs) (a : Attempt)
    (hit : a ∈ publishAttempts args run) : resourceScope run args a := by
  obtain ⟨t,found,issued⟩ := List.mem_flatMap.mp hit
  obtain ⟨p,target,_,hp,_,_,_,_,path,content,mode⟩ := publication_bound _ _ _ _ _ _ _ issued
  refine ⟨content,t,p,by simpa using found,hp,?_⟩
  rcases mode with ⟨full,rfl⟩ | ⟨workspace,resolved,rs,r,rootsEq,member,under⟩
  · exact Or.inl ⟨full,path⟩
  · exact Or.inr ⟨workspace,target,r,resolved,path,root_origin _ _ _ _ rootsEq member,under⟩

theorem write_scope (run : Run) (e : ApprovalLifetime.Entry WriteArgs) (a : Attempt)
    (hit : a ∈ attempts e run) : covers run e a := publish_scope run e.capture.args a hit

theorem approved_write (id : String) (s : ApprovalLifetime.State WriteArgs) (act : Action WriteArgs)
    (dispatch : Waterfall.Dispatch) (run : Run) :
    Holds ⟨admits id s act, refused act, covers run⟩ (events id s act dispatch run) := by
  cases h : (transition id s act).2 with
  | none => simp [events,h,Holds]
  | some e =>
    by_cases skip : (e.capture.tool != "write" || Waterfall.nativeCount dispatch != 1) = true
    · simp [events,h,skip,Holds]
    · obtain ⟨t,w,ans,reply,pending,abort,i,owner,peer,key,client,approved,accepted,ready,entry⟩ := (entry_iff ..).mp h
      have tool : e.capture.tool = "write" := by simpa using (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr skip)).1
      have granted : admits id s act e := ⟨t,w,approved ▸ reply,pending,abort,i,owner,peer,key,client,accepted,ready,entry,tool⟩
      have pass : ¬ refused act := by
        rintro ⟨w',raw,rejected,other⟩
        have same : Action.reply w (.result "allowed-once") = Action.reply w' (.result raw) :=
          (approved ▸ reply).symm.trans rejected
        cases same
        exact other rfl
      simp only [events,h,skip,Id.run,pure]
      refine ⟨?_,fun _ _ => pass,?_⟩
      · intro ev hit
        rcases List.mem_cons.mp hit with rfl | mem
        · exact granted
        · obtain ⟨r,_,rfl⟩ := List.mem_map.mp mem
          exact granted
      · intro b r hit
        rcases List.mem_cons.mp hit with impossible | mem
        · contradiction
        · obtain ⟨a,issued,eq⟩ := List.mem_map.mp mem
          cases eq
          exact write_scope run e r issued

end Dsh
end HarnessSecurity.P1Verdict
