import PiQueuedEntry
import PiHookRegistrations
import «PiToolPolicyProgram.types»

namespace HarnessSecurity.PiToolPolicy
open PiInvocation PiPendingTools PiQueuedEntry

/-- A reference identifies the truthy JS result object, including an object
    whose optional block field is absent. skip includes undefined. -/
inductive Answer
  | skip
  | answer (ref : Nat) (blockAtHandler : Bool)
  | failed
  deriving DecidableEq, Repr

inductive Reply
  | returned (ref : Option Nat)
  | failed
  deriving DecidableEq, Repr

inductive Turn
  | more (last : Option Nat)
  | stop (reply : Reply)

private def normalTurn (last ref : Option Nat) (blocked : Bool) : Turn :=
  match Pure.policyHandlerStage ref.isSome blocked with
  | "stop" => .stop (.returned ref)
  | "replace" => .more ref
  | _ => .more last

def decideTurn (last : Option Nat) : Answer → Turn
  | .failed => .stop .failed
  | .skip => normalTurn last none false
  | .answer ref blocked => normalTurn last (some ref) blocked

structure Report (S : Type) where
  heap : S
  visited : List Nat
  reply : Reply

/-- Each handler runs against the heap left by its predecessor. This includes
    mutations of the validated input object and registration changes. The
    list of function identities used by the current call is a snapshot. -/
def scan (invoke : Nat → S → S × Answer) : List Nat → S → Option Nat → Report S
  | [], s, last => ⟨s,[],.returned last⟩
  | h :: rest, s, last =>
    let (next,out) := invoke h s
    match decideTurn last out with
    | .stop r => ⟨next,[h],r⟩
    | .more acc =>
      let tail := scan invoke rest next acc
      {tail with visited := h :: tail.visited}

def registered (groups : List (List Nat)) := groups.any fun hs => Pure.policyHandlers true (!hs.isEmpty)

def dispatch (live : List (List Nat)) (initial : S)
    (setup : S → S × Option (List (List Nat))) (invoke : Nat → S → S × Answer) : Report S :=
  if Pure.policySkip (registered live) then ⟨initial,[],.returned none⟩ else
    let (ready,batches) := setup initial
    match batches with
    | none => ⟨ready,[],.failed⟩
    | some snapshot => scan invoke snapshot.flatten ready none

def continuation (invoke : Nat → S → S × Answer) (s : S × Option Nat) (h : Nat) : Option (S × Option Nat) :=
  let (next,out) := invoke h s.1
  match decideTurn s.2 out with
  | .more acc => some (next,acc)
  | .stop _ => none

/-- Any finite prefix of non-stopping invocations is executed in registration
    order. Mutations and the last returned object survive into the suffix. -/
theorem prefix_scan (invoke : Nat → S → S × Answer) (pre rest : List Nat) (s t : S)
    (last kept : Option Nat) (ok : pre.foldlM (continuation invoke) (s,last) = some (t,kept)) :
    scan invoke (pre ++ rest) s last =
      {scan invoke rest t kept with visited := pre ++ (scan invoke rest t kept).visited} := by
  induction pre generalizing s last with
  | nil => simp at ok; rcases ok with ⟨rfl,rfl⟩; rfl
  | cons h tail ih =>
    cases step : invoke h s with
    | mk next out =>
      cases take : decideTurn last out with
      | stop r => simp [List.foldlM_cons,continuation,step,take] at ok
      | more acc =>
        simp [List.foldlM_cons,continuation,step,take] at ok
        simp [scan,step,take,ih next acc ok]

/-- The first throwing or visibly blocking handler ends this dispatch.
    Later registrations in the same or any later extension do not run. -/
theorem first_stop (live snapshot : List (List Nat)) (initial ready s t : S) (setup invoke)
    (pre rest : List Nat) (h : Nat) (last : Option Nat) (out : Answer) (r : Reply)
    (active : registered live = true) (ctx : setup initial = (ready,some snapshot))
    (order : snapshot.flatten = pre ++ h :: rest)
    (prefixOk : pre.foldlM (continuation invoke) (ready,none) = some (s,last))
    (called : invoke h s = (t,out)) (stops : decideTurn last out = .stop r) :
    dispatch live initial setup invoke = ⟨t,pre ++ [h],r⟩ := by
  simp only [dispatch,active,Pure.policySkip,decide_not,ctx,order]
  rw [prefix_scan invoke pre _ ready s none last prefixOk]
  simp [scan,called,stops]

theorem no_handlers (live : List (List Nat)) (s : S) (setup invoke) (empty : registered live = false) :
    dispatch live s setup invoke = ⟨s,[],.returned none⟩ := by simp [dispatch,Pure.policySkip,empty]

/-- An unhandled exception from context creation or a handler becomes a failed
    pre-call hook. A successful return hands its result object to the agent
    loop, which reads its current block property after awaiting the hook. -/
def gates (r : Reply) (atAgent : Nat → Bool) (early late jobAbort : Bool) : Gates :=
  match r with
  | .failed => ⟨early,true,false,late,false,jobAbort⟩
  | .returned ref => ⟨early,true,true,late,Pure.policyDeny (ref.any atAgent),jobAbort⟩

def permits (r : Reply) (atAgent : Nat → Bool) : Bool :=
  match r with
  | .failed => false
  | .returned ref => !(ref.any atAgent)

theorem policy_entry_iff (initial : Live) (c : Call) (held global : Bool) (mode : Tool → Bool)
    (start wait later : List Action) (present early late ctx : Bool) (code : Codec) (e : PiInvocation.Entry)
    (live : List (List Nat)) (s : S) (setup invoke) (atAgent : Nat → Bool) :
    let x := atDispatch initial c held global mode start wait
    let r := (dispatch live s setup invoke).reply
    finish (advance (capture x c present early code) later) (gates r atAgent early late false) ctx = some e ↔
      present = true ∧ Pure.piCallable (x.catalog.cfg.exposure c.name) ((names x.state).contains c.name) = true ∧
      registry x.catalog.cfg x.catalog.all c.name = some e.tool ∧
      (∃ raw, code.prepare e.tool c.raw = some raw ∧ code.validate e.tool raw = some e.args) ∧
      e.id = c.id ∧ early = false ∧ permits r atAgent = true ∧ late = false ∧ ctx = true := by
  let r := (dispatch live s setup invoke).reply
  let g := gates r atAgent early late false
  have a : g.aborted = early := by cases h : r <;> simp [g,gates,h]
  have prev := history_entry_iff initial c held global mode start wait later present g code ctx e
  rw [a] at prev
  dsimp only at prev ⊢
  rw [prev]
  change _ ↔ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ permits r atAgent = true ∧ _ ∧ _
  cases h : r <;> simp [g,gates,h,permits,Pure.policyDeny,and_assoc,and_comm,and_left_comm]

/-- All scheduler routes reject a thrown hook or an object the agent reads as
    blocking. No choice of tool list or argument codec changes that decision. -/
theorem refused_body (r : Reply) (atAgent : Nat → Bool) (early late job ctx : Bool)
    (route : PermissionEntry.PiRoute) (ts : List Tool) (c : Call) (code : Codec)
    (denied : permits r atAgent = false) :
    enter route ts c (gates r atAgent early late job) code ctx = none := by
  cases entry : enter route ts c (gates r atAgent early late job) code ctx with
  | none => rfl
  | some e =>
    have pass := ((enter_iff ..).mp entry).2.2.2.2.1
    cases r <;> simp_all [gates,permits,Pure.policyDeny]

theorem exception_stops_body (live snapshot : List (List Nat)) (initial ready s t : S) (setup invoke)
    (pre rest : List Nat) (h : Nat) (last : Option Nat)
    (active : registered live = true) (ctx : setup initial = (ready,some snapshot))
    (order : snapshot.flatten = pre ++ h :: rest)
    (prefixOk : pre.foldlM (continuation invoke) (ready,none) = some (s,last))
    (called : invoke h s = (t,.failed)) (atAgent : Nat → Bool) (early late job toolCtx : Bool)
    (route : PermissionEntry.PiRoute) (ts : List Tool) (c : Call) (code : Codec) :
    enter route ts c (gates (dispatch live initial setup invoke).reply atAgent early late job)
      code toolCtx = none := by
  rw [first_stop live snapshot initial ready s t setup invoke pre rest h last .failed .failed
    active ctx order prefixOk called rfl]
  apply refused_body
  rfl

theorem veto_stops_body (live snapshot : List (List Nat)) (initial ready s t : S) (setup invoke)
    (pre rest : List Nat) (h ref : Nat) (last : Option Nat)
    (active : registered live = true) (ctx : setup initial = (ready,some snapshot))
    (order : snapshot.flatten = pre ++ h :: rest)
    (prefixOk : pre.foldlM (continuation invoke) (ready,none) = some (s,last))
    (called : invoke h s = (t,.answer ref true)) (atAgent : Nat → Bool) (veto : atAgent ref = true)
    (early late job toolCtx : Bool) (route : PermissionEntry.PiRoute) (ts : List Tool) (c : Call) (code : Codec) :
    enter route ts c (gates (dispatch live initial setup invoke).reply atAgent early late job)
      code toolCtx = none := by
  rw [first_stop live snapshot initial ready s t setup invoke pre rest h last (.answer ref true)
    (.returned (some ref)) active ctx order prefixOk called rfl]
  apply refused_body
  simp [permits,veto]

/-- If no callback stops, dispatch visits the whole post-setup snapshot in
    order and returns the last truthy result, even when later handlers skip. -/
theorem full_snapshot (live snapshot : List (List Nat)) (initial ready finalState : S)
    (setup invoke) (last : Option Nat) (active : registered live = true)
    (ctx : setup initial = (ready,some snapshot))
    (ok : snapshot.flatten.foldlM (continuation invoke) (ready,none) = some (finalState,last)) :
    dispatch live initial setup invoke = ⟨finalState,snapshot.flatten,.returned last⟩ := by
  have allDone := prefix_scan invoke snapshot.flatten [] ready finalState none last ok
  simpa [dispatch,active,Pure.policySkip,ctx,scan] using allDone

private theorem scan_origin (invoke : Nat → S → S × Answer) (hs : List Nat) (s : S)
    (last : Option Nat) (ref : Nat) (returned : (scan invoke hs s last).reply = .returned (some ref)) :
    last = some ref ∨ ∃ h ∈ hs, ∃ before after b, invoke h before = (after,.answer ref b) := by
  induction hs generalizing s last with
  | nil => simpa [scan] using returned
  | cons h tail ih =>
    obtain ⟨next,out,eq⟩ : ∃ next out, invoke h s = (next,out) := ⟨_,_,rfl⟩
    have carry (acc : Option Nat) (go : decideTurn last out = .more acc) :
        acc = some ref ∨ ∃ k ∈ tail, ∃ before after b, invoke k before = (after,.answer ref b) := by
      apply ih next acc
      simpa [scan,eq,go] using returned
    cases out with
    | failed => simp [scan,eq,decideTurn] at returned
    | skip =>
      obtain old | ⟨k,mem,w⟩ := carry last rfl
      · exact Or.inl old
      · exact Or.inr ⟨k,List.mem_cons_of_mem _ mem,w⟩
    | answer id blocked =>
      have source (same : id = ref) : ∃ k ∈ h :: tail, ∃ before after b, invoke k before = (after,.answer ref b) :=
        ⟨h,by simp,s,next,blocked,by simpa [same] using eq⟩
      cases blocked with
      | true =>
        have same : id = ref := by simpa [scan,eq,decideTurn,normalTurn,Pure.policyHandlerStage] using returned
        exact Or.inr (source same)
      | false =>
        obtain keep | ⟨k,mem,w⟩ := carry (some id) rfl
        · exact Or.inr (source (Option.some.inj keep))
        · exact Or.inr ⟨k,List.mem_cons_of_mem _ mem,w⟩

theorem result_origin (live snapshot : List (List Nat)) (initial ready : S) (setup invoke)
    (active : registered live = true) (ctx : setup initial = (ready,some snapshot)) (ref : Nat)
    (returned : (dispatch live initial setup invoke).reply = .returned (some ref)) :
    ∃ h ∈ snapshot.flatten, ∃ before after b, invoke h before = (after,.answer ref b) := by
  simp [dispatch,active,Pure.policySkip,ctx] at returned
  exact (scan_origin invoke snapshot.flatten ready none ref returned).resolve_left (by simp)

/-- The CLI built-in factory entry points with a literal tool_call registration. -/
theorem stock_direct_registrations :
    ((PiPayloadHook.directRegistrations.filter fun p => p.2.contains "tool_call").map Prod.fst) = ["mcp"] := by decide

/-- The stock MCP readiness callback has bare returns and a final awaited
    wait. Observations before both early guards can also throw. -/
def mcpReadiness (found empty : Bool) (lookupOk readyScanOk waitOk : Bool) : Answer :=
  if !lookupOk then .failed else if Pure.policyNoTool found then .skip else
    if !readyScanOk then .failed else if Pure.policyNoReady empty then .skip else
      if waitOk then .skip else .failed

theorem stock_readiness_no_decision (found empty lookupOk readyScanOk waitOk : Bool) :
    let a := mcpReadiness found empty lookupOk readyScanOk waitOk
    a = .skip ∨ a = .failed := by
  unfold mcpReadiness
  split_ifs <;> simp

/-- Specialization for a call whose only installed handler is the stock MCP
    callback. A normal readiness return has the same entry conditions as an
    empty policy result. A readiness exception closes every scheduler route. -/
theorem stock_only_dispatch (live : List (List Nat)) (id : Nat) (s ready after : S)
    (setup invoke) (active : registered live = true) (ctx : setup s = (ready,some [[id]]))
    (found empty lookupOk readyScanOk waitOk : Bool)
    (called : invoke id ready = (after,mcpReadiness found empty lookupOk readyScanOk waitOk)) :
    let r := dispatch live s setup invoke
    r.visited = [id] ∧ r.heap = after ∧
    (r.reply = .returned none ↔ mcpReadiness found empty lookupOk readyScanOk waitOk = .skip) ∧
    (r.reply = .failed ↔ mcpReadiness found empty lookupOk readyScanOk waitOk = .failed) := by
  rcases stock_readiness_no_decision found empty lookupOk readyScanOk waitOk with pass | fail
  · simp [dispatch,Pure.policySkip,active,ctx,scan,called,pass,decideTurn,normalTurn,Pure.policyHandlerStage]
  · simp [dispatch,Pure.policySkip,active,ctx,scan,called,fail,decideTurn]

end HarnessSecurity.PiToolPolicy
