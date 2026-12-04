import ScopeLineage
import GatewayApply
import ResourceResolution
import «PresetSwitchProgram.types»

namespace HarnessSecurity.PresetSwitch
open Lean Remote
def action := "agentPresets/select"

def plan (workspaceFirst : Bool) : Resolution.Plan :=
  let sess := ("session",Resolution.DefaultSource.resolver .absent)
  let ws := ("workspace",Resolution.DefaultSource.field "workspaceId")
  ⟨if workspaceFirst then [ws,sess] else [sess,ws],none,[⟨"agentId",some "session"⟩,⟨"agentPreset",none⟩],[]⟩

def args (sid name : String) : Resolution.Args := fun k =>
  if k = "agentId" then some (.str sid) else if k = "agentPreset" then some (.str name) else none

def groups (order : Bool) (sid name : String) := Resolution.selectedSources (plan order) (args sid name)

theorem selection_resources (order : Bool) (sid name : String) :
    callResources (groups order sid name) = if sid.isEmpty then none else some [session sid] := by
  have shape : groups order sid name =
      (if order then [("workspace",some []),("session",some [some sid])]
       else [("session",some [some sid]),("workspace",some [])]) := by cases order <;> rfl
  rw [shape]
  cases order <;> by_cases h : sid = "" <;> simp [callResources,collectGroups,h,session]

theorem gate_exact (order owner available : Bool) (sid name : String) (rules : Snapshot) :
    gate owner action (groups order sid name) available rules = true ↔
    owner = true ∨ (sid.isEmpty = false ∧ available = true ∧ permittedAt rules action 0 (session sid)) := by
  rw [gateway_iff,selection_resources]
  cases sid.isEmpty <;> simp [action]
  grind

structure Boundary where
  opened : Option Nat := none
  last : Nat := 0
  deriving Repr, DecidableEq

inductive Event | start (seq turn : Nat) | finish | other deriving Repr, DecidableEq

def project (b : Boundary) : Event → Boundary
  | .start seq turn => ⟨some seq,turn⟩
  | .finish => {b with opened := none}
  | .other => b

def blank (b : Boundary) := !Pure.psLocked b.opened.isSome b.last

theorem blank_exact (b : Boundary) : blank b = true ↔ b.opened = none ∧ b.last = 0 := by
  cases b with | mk o n => cases o <;> simp [blank,Pure.psLocked]

private theorem positive_stays (b : Boundary) (es : List Event) (positive : b.last > 0)
    (well : ∀ s t, Event.start s t ∈ es → t > 0) : (es.foldl project b).last > 0 := by
  induction es generalizing b with
  | nil => exact positive
  | cons e es ih =>
    apply ih
    · cases e with
      | start s t => exact well s t (by simp)
      | finish | other => exact positive
    · intro s t h; exact well _ _ (List.mem_cons_of_mem _ h)

theorem positive_turn_locks_selection (b : Boundary) (pre post : List Event) (seq turn : Nat) (p : turn > 0)
    (well : ∀ s t, Event.start s t ∈ post → t > 0) :
    blank ((pre ++ .start seq turn :: post).foldl project b) = false := by
  simp only [List.foldl_append,List.foldl_cons]
  have pos := positive_stays (project (pre.foldl project b) (.start seq turn)) post p well
  cases h : blank _ <;> try rfl
  obtain ⟨_,eq⟩ := (blank_exact _).mp h
  omega

structure Agent where
  objectId : Nat
  sessionObject : Nat
  scope : Nat
  deriving Repr, DecidableEq

structure Request where
  sid : String
  name : String
  deriving Repr, DecidableEq

/-- Observable request sent by the seat's apply method. User-facing blankness
    and the session projection are sampled separately from the host boundary. -/
def seatRequest (busy : Bool) (staged sid : Option String) (uiBlank : Bool) (shown : Option String) : Option Request := do
  guard (!busy)
  let name ← staged
  let id ← sid
  guard (!Pure.psSeatSkip uiBlank (shown == some name))
  return ⟨id,name⟩

theorem seat_exact (busy : Bool) (staged sid : Option String) (uiBlank : Bool) (shown : Option String) (r : Request) :
    seatRequest busy staged sid uiBlank shown = some r ↔
    busy = false ∧ staged = some r.name ∧ sid = some r.sid ∧ uiBlank = true ∧ shown ≠ some r.name := by
  rcases r with ⟨id,name⟩
  cases busy <;> cases uiBlank <;> cases staged <;> cases sid <;>
    simp [seatRequest,Pure.psSeatSkip,guard]
  all_goals grind

structure Env where
  live : Bool
  owner : Bool
  available : Bool
  order : Bool
  rules : Snapshot
  lookup : String → Option Agent

/-- The Web seat sends two strings. After wire decoding the resource gate
    runs before the Agent lookup, which captures the object used by select. -/
def admitted (env : Env) (r : Request) : Option Agent := do
  guard env.live
  guard (gate env.owner action (groups env.order r.sid r.name) env.available env.rules)
  env.lookup r.sid

theorem admission_iff (env : Env) (r : Request) (a : Agent) : admitted env r = some a ↔
    env.live = true ∧ gate env.owner action (groups env.order r.sid r.name) env.available env.rules = true ∧
    env.lookup r.sid = some a := by
  cases l : env.live <;> cases g : gate env.owner action (groups env.order r.sid r.name) env.available env.rules <;> simp [admitted,guard,l,g]

inductive Append | beforeFailure | afterFailure | returned deriving Repr, DecidableEq

structure Read where
  boundary : Boundary
  current : Option Nat
  joined : Option Nat
  projected : Option String
  attempts : List DelegationPreset.Attempt
  /-- Binding read after asynchronous retain. Independent of joined above. -/
  atBind : Option Nat
  /-- A scope key exists and the requested new link succeeds. -/
  hasScope : Bool
  linkOK : Bool
  /-- Binding cleanup, lease cleanup, and announcement finish. -/
  afterBind : Bool
  nameOf : Nat → String
  append : Append

inductive Effect
  | parentLink (scope generation : Nat)
  | journal (sessionObject : Nat) (name : String)
  deriving DecidableEq, Repr

structure Result where
  effects : List Effect := []
  value : Option String := none
  deriving DecidableEq, Repr

def unchanged (q : Read) (r : Request) :=
  Pure.psSame q.current.isSome (q.joined == q.current) (q.projected == some r.name)

def save (q : Read) (a : Agent) (g : Nat) : Result :=
  if !q.afterBind then {} else
  let id := q.nameOf g
  match q.append with
  | .beforeFailure => {}
  | .afterFailure => ⟨[.journal a.sessionObject id],none⟩
  | .returned => ⟨[.journal a.sessionObject id],some id⟩

def mounted (q : Read) (a : Agent) (g : Nat) : Result :=
  if !q.hasScope then {} else
  if q.atBind = some g then save q a g else
  if q.linkOK then
    let t := save q a g
    {t with effects := .parentLink a.scope g :: t.effects}
  else {}

def select (r : Request) (a : Agent) (q : Read) : Result :=
  if !blank q.boundary then {} else
  if unchanged q r then ⟨[],some r.name⟩ else
  match DelegationPreset.retain q.attempts with
  | none => {}
  | some (_,g) => mounted q a g

def web (env : Env) (r : Request) (read : Agent → Read) : Result :=
  match admitted env r with | none => {} | some a => select r a (read a)

theorem same_exact (q : Read) (r : Request) : unchanged q r = true ↔
    ∃ g, q.current = some g ∧ q.joined = some g ∧ q.projected = some r.name := by
  cases hc : q.current <;> simp [unchanged,Pure.psSame,hc]

theorem link_exact (q : Read) (r : Request) (a : Agent) (scope g : Nat) :
    .parentLink scope g ∈ (select r a q).effects ↔
    blank q.boundary = true ∧ unchanged q r = false ∧ (∃ record, DelegationPreset.retain q.attempts = some (record,g)) ∧
    q.hasScope = true ∧ q.atBind ≠ some g ∧ q.linkOK = true ∧ scope = a.scope := by
  cases b : blank q.boundary <;> cases u : unchanged q r <;> simp [select,b,u]
  cases h : DelegationPreset.retain q.attempts with
  | none => simp
  | some pair =>
    rcases pair with ⟨record,gen⟩
    cases hs : q.hasScope <;> cases lk : q.linkOK <;> cases done : q.afterBind <;> cases ap : q.append <;>
      by_cases eq : q.atBind = some gen <;> simp [mounted,save,hs,lk,done,ap,eq] <;> grind

theorem journal_exact (q : Read) (r : Request) (a : Agent) (sessionObject : Nat) (name : String) :
    .journal sessionObject name ∈ (select r a q).effects ↔
    blank q.boundary = true ∧ unchanged q r = false ∧ ∃ record g,
      DelegationPreset.retain q.attempts = some (record,g) ∧ q.hasScope = true ∧
      (q.atBind = some g ∨ q.linkOK = true) ∧ q.afterBind = true ∧ q.append ≠ .beforeFailure ∧
      sessionObject = a.sessionObject ∧ name = q.nameOf g := by
  cases b : blank q.boundary <;> cases u : unchanged q r <;> simp [select,b,u]
  cases h : DelegationPreset.retain q.attempts with
  | none => simp
  | some pair =>
    rcases pair with ⟨record,gen⟩
    cases hs : q.hasScope <;> cases lk : q.linkOK <;> cases done : q.afterBind <;> cases ap : q.append <;>
      by_cases eq : q.atBind = some gen <;> simp [mounted,save,hs,lk,done,ap,eq]

theorem web_link_authority (env : Env) (r : Request) (read : Agent → Read) (scope g : Nat)
    (hit : .parentLink scope g ∈ (web env r read).effects) :
    env.live = true ∧ (env.owner = true ∨ (r.sid.isEmpty = false ∧ env.available = true ∧
      permittedAt env.rules action 0 (session r.sid))) ∧ ∃ a, env.lookup r.sid = some a ∧
      scope = a.scope ∧ (read a).boundary.opened = none ∧ (read a).boundary.last = 0 ∧
      ∃ record, DelegationPreset.retain (read a).attempts = some (record,g) := by
  cases h : admitted env r with
  | none => simp [web,h] at hit
  | some a =>
    have auth := (admission_iff ..).mp h
    obtain ⟨blank,_,lease,_,_,_,context⟩ := (link_exact ..).mp (by simpa [web,h] using hit)
    exact ⟨auth.1,(gate_exact ..).mp auth.2.1,a,auth.2.2,context,(blank_exact _).mp blank |>.1,(blank_exact _).mp blank |>.2,lease⟩

/-- Specialization at validated string inputs. In either descriptor mode the
    agent lookup decodes the same SessionId string. The type identity is used
    by the strict lookup's provider check. -/
def decodeString (mode : String) (v : Json) : Option (Option Json) :=
  match v with
  | .str _ => some (some v)
  | _ => if mode = "strict" then none else some (some v)

def endpoint (mode : String) (typeId : Nat) : GatewayApply.Definition :=
  let id : HttpRouting.Param := ⟨"agentId","lookup",mode,false,decodeString mode⟩
  let name : HttpRouting.Param := ⟨"agentPreset","json",mode,false,decodeString mode⟩
  ⟨[id,name],"agentPresets","agentPresets","select",none,false,false,none,
    fun p=>if p.wire = "agentId" then some ⟨"agent","agentId",mode,typeId,some⟩ else none⟩

def wireEntries (r : Request) : HttpRouting.Entries :=
  [("agentId",some (.str r.sid)),("agentPreset",some (.str r.name))]

def webHost (h : GatewayApply.Host) (typeId : Nat) (agents : String → Option Nat) : GatewayApply.Host :=
  {h with providers := fun k=>if k = "agent" then some ⟨"agentId",typeId,fun j=>j.bind fun
    | .str id => agents id | _ => none⟩ else h.providers k}

theorem prepared_target (h : GatewayApply.Host) (mode : String) (typeId : Nat) (agents : String → Option Nat)
    (r : Request) (wire : GatewayApply.Request) (p : GatewayApply.Prepared)
    (ready : GatewayApply.prepare (webHost h typeId agents) ⟨wire,endpoint mode typeId,wireEntries r⟩ = some p) :
    ∃ obj, agents r.sid = some obj ∧ p.args = [.resolved obj,.json (.str r.name)] ∧
      p.request = wire ∧ p.member = "select" ∧ p.service = "agentPresets" := by
  obtain ⟨_,_,_,_,_,xs,_,_,argMap,_,_,rfl⟩ := (GatewayApply.prepare_iff ..).mp ready
  cases a : agents r.sid with
  | none =>
    simp [webHost,endpoint,wireEntries,GatewayApply.Definition.schema,GatewayApply.parameter,
      GatewayApply.resolveLookup,HttpRouting.valueAt,Pure.gaBadProvider,decodeString,a] at argMap
  | some obj =>
    have argv : xs = [.resolved obj,.json (.str r.name)] := by
      simpa [webHost,endpoint,wireEntries,GatewayApply.Definition.schema,GatewayApply.parameter,
        GatewayApply.resolveLookup,HttpRouting.valueAt,Pure.gaBadProvider,decodeString,a] using argMap.symm
    exact ⟨obj,rfl,by simp [GatewayApply.packet,endpoint,argv],rfl,rfl,rfl⟩

/-- All business effects are obtained by calling the Agent object and preset
    string that actually occupy the prepared argument slots. -/
def applied (p : GatewayApply.Prepared) (byRef : Nat → Agent) (read : Agent → Read) : Result :=
  match p.args with
  | [.resolved obj,.json (.str name)] => select ⟨"",name⟩ (byRef obj) (read (byRef obj))
  | _ => {}

theorem gateway_link (reg : DescriptorRegistry.State GatewayApply.Definition) (src : String → Option GatewayApply.Definition)
    (t : HttpRouting.Tables) (x : HttpRouting.Access) (wire : GatewayApply.Request) (r : Request)
    (mode : String) (typeId : Nat) (order : Bool) (h : GatewayApply.Host) (agents : String → Option Nat)
    (byRef : Nat → Agent) (read : Agent → Read) (p : GatewayApply.Prepared) (scope g : Nat)
    (definition : DescriptorRegistry.resolve reg src wire.endpoint = some (endpoint mode typeId))
    (values : HttpRouting.validate (endpoint mode typeId).schema wire.raw = some (wireEntries r))
    (resources : x.resources (endpoint mode typeId).schema (wireEntries r) = groups order r.sid r.name)
    (invoked : GatewayApply.invocation reg src t x wire (webHost h typeId agents) false = some p)
    (hit : .parentLink scope g ∈ (applied p byRef read).effects) :
    let checked := GatewayApply.checked (endpoint mode typeId) x (wireEntries r)
    x.liveAtPrepare wire.peer = true ∧
      (t.role wire.peer = "owner" ∨ (r.sid.isEmpty = false ∧ x.available wire.peer checked = true ∧
        permittedAt (x.bindings wire.peer checked) action 0 (session r.sid))) ∧
      ∃ obj, agents r.sid = some obj ∧ p.args = [.resolved obj,.json (.str r.name)] ∧ scope = (byRef obj).scope ∧
        (read (byRef obj)).boundary.opened = none ∧ (read (byRef obj)).boundary.last = 0 ∧
        ∃ record, DelegationPreset.retain (read (byRef obj)).attempts = some (record,g) := by
  obtain ⟨s,pass,ready,_⟩ := (GatewayApply.invocation_iff ..).mp invoked
  obtain ⟨live,d,v,hd,hv,auth,rfl⟩ := (GatewayApply.admit_iff ..).mp pass
  rw [definition] at hd
  obtain rfl := Option.some.inj hd
  rw [values] at hv
  obtain rfl := Option.some.inj hv
  obtain ⟨obj,found,argv,_,_,_⟩ := prepared_target _ _ _ _ _ _ _ ready
  have link := (link_exact _ ⟨"",r.name⟩ (byRef obj) scope g).mp (by simpa [applied,argv] using hit)
  obtain ⟨blank,_,lease,_,_,_,context⟩ := link
  have gateOK : gate (t.role wire.peer == "owner") action (groups order r.sid r.name)
      (x.available wire.peer (GatewayApply.checked (endpoint mode typeId) x (wireEntries r)))
      (x.bindings wire.peer (GatewayApply.checked (endpoint mode typeId) x (wireEntries r))) = true := by
    have ep : (endpoint mode typeId).schema.action = action := by rfl
    simpa only [GatewayApply.allowed,GatewayApply.checked,resources,ep] using auth
  exact ⟨live,by simpa using (gate_exact ..).mp gateOK,obj,found,argv,context,((blank_exact _).mp blank).1,
    ((blank_exact _).mp blank).2,lease⟩

def wireArgs (r : Request) := Json.mkObj [("agentId",.str r.sid),("agentPreset",.str r.name)]

theorem web_values (strict : Bool) (ty : Nat) (r : Request) :
    HttpRouting.validate (endpoint (if strict then "strict" else "src-json") ty).schema (wireArgs r) = some (wireEntries r) := by
  cases strict <;> rfl

/-- Specialize the resource resolver for the two string arguments sent by the
    Web client. Other shapes keep their ordinary gateway resource resolver. -/
def webAccess (base : HttpRouting.Access) (order : Bool) : HttpRouting.Access :=
  {base with resources := fun desc values =>
    match (HttpRouting.valueAt values "agentId").join,(HttpRouting.valueAt values "agentPreset").join with
    | some (.str id),some (.str name) => if desc.action = action then groups order id name else base.resources desc values
    | _,_ => base.resources desc values}

/-- Ticket identity includes the object captured by the gateway before the
    registry waits on its per-Agent-ID promise. -/
structure Ticket where
  env : Env
  request : Request
  captured : Agent

structure Completed where
  ticket : Ticket
  observations : Read

structure Queue where
  accepted : List Ticket := []
  waiting : List Ticket := []
  active : Option Ticket := none
  finished : List Completed := []

inductive Message
  | submit (env : Env) (request : Request)
  | beginTurn
  | settle (observations : Read)

/-- Project notifications to one registry queue key. Begin/resolution are
    the previous guard's then callback and this callback's settlement. A
    new submission appends behind both a running and an already queued job. -/
def advance (keyOf : Agent → String) (key : String) (s : Queue) : Message → Queue
  | .submit env req =>
    match admitted env req with
    | none => s
    | some a => if keyOf a = key then
        let t := Ticket.mk env req a
        {s with accepted := s.accepted ++ [t],waiting := s.waiting ++ [t]} else s
  | .beginTurn =>
    match s.active,s.waiting with
    | none,t::tail => {s with active := some t,waiting := tail}
    | _,_ => s
  | .settle q =>
    match s.active with
    | none => s
    | some t => {s with active := none,finished := s.finished ++ [⟨t,q⟩]}

def Ordered (s : Queue) := s.accepted = s.finished.map Completed.ticket ++ s.active.toList ++ s.waiting
def Captured (keyOf : Agent → String) (key : String) (s : Queue) :=
  ∀ t ∈ s.accepted, admitted t.env t.request = some t.captured ∧ keyOf t.captured = key

private theorem preserve (keyOf : Agent → String) (key : String) (s : Queue) (op : Message)
    (ord : Ordered s) (cap : Captured keyOf key s) :
    Ordered (advance keyOf key s op) ∧ Captured keyOf key (advance keyOf key s op) := by
  cases op with
  | submit env r =>
    cases h : admitted env r with
    | none => simpa [advance,h] using And.intro ord cap
    | some a =>
      by_cases matchKey : keyOf a = key
      · constructor
        · simpa [advance,h,matchKey,Ordered,List.append_assoc] using congrArg (· ++ [Ticket.mk env r a]) ord
        · intro t mem
          simp [advance,h,matchKey] at mem
          rcases mem with m | rfl
          · exact cap _ m
          · exact ⟨h,matchKey⟩
      · simpa [advance,h,matchKey] using And.intro ord cap
  | beginTurn =>
    cases a : s.active <;> cases w : s.waiting <;>
      simp_all [advance,Ordered,Captured,List.append_assoc]
  | settle q =>
    cases a : s.active <;> simp_all [advance,Ordered,Captured,List.append_assoc]

theorem ordered_histories (keyOf : Agent → String) (key : String) (events : List Message) :
    let final := events.foldl (advance keyOf key) {}
    Ordered final ∧ Captured keyOf key final := by
  have general (s : Queue) (ok : Ordered s ∧ Captured keyOf key s) :
      Ordered (events.foldl (advance keyOf key) s) ∧ Captured keyOf key (events.foldl (advance keyOf key) s) := by
    induction events generalizing s with
    | nil => exact ok
    | cons e es ih => exact ih _ (preserve _ _ _ _ ok.1 ok.2)
  exact general {} ⟨rfl,by simp [Captured]⟩

/-- The i-th completed request is the i-th admitted request, including when
    an earlier one failed. Proofs concern effects of this particular ticket. -/
theorem completed_link_authority (keyOf : Agent → String) (key : String) (events : List Message)
    (i : Nat) (done : Completed) (scope g : Nat) :
    let s := events.foldl (advance keyOf key) {}
    s.finished[i]? = some done →
    .parentLink scope g ∈ (select done.ticket.request done.ticket.captured done.observations).effects →
    s.accepted[i]? = some done.ticket ∧ keyOf done.ticket.captured = key ∧ scope = done.ticket.captured.scope ∧
    done.ticket.env.lookup done.ticket.request.sid = some done.ticket.captured ∧
    (done.ticket.env.owner = true ∨
      (done.ticket.request.sid.isEmpty = false ∧ done.ticket.env.available = true ∧
        permittedAt done.ticket.env.rules action 0 (session done.ticket.request.sid))) ∧
    done.observations.boundary.opened = none ∧ done.observations.boundary.last = 0 := by
  dsimp only
  intro h effect
  obtain ⟨ord,cap⟩ := ordered_histories keyOf key events
  have ix := (List.getElem?_eq_some_iff.mp h).choose
  have pos : ((events.foldl (advance keyOf key) {}).accepted)[i]? = some done.ticket := by
    rw [ord,List.append_assoc,List.getElem?_append_left (by simpa using ix)]
    simp [List.getElem?_map,h]
  obtain ⟨was,queueKey⟩ := cap _ (List.mem_of_getElem? pos)
  obtain ⟨blank,_,_,_,_,_,own⟩ := (link_exact ..).mp effect
  have gateOK := ((admission_iff ..).mp was).2
  exact ⟨pos,queueKey,own,gateOK.2,(gate_exact ..).mp gateOK.1,((blank_exact _).mp blank).1,((blank_exact _).mp blank).2⟩

/-- Whether the actual write in bindScopeParent or its returned closure is
    reached, including successful writes of the same parent. -/
noncomputable def edgeWrite (s : ScopeLineage.Valid) (op : ScopeLineage.Change) : Option (Nat × Nat) :=
  match ScopeLineage.requested s.val op with
  | none => none
  | some (key,parent) =>
    match ScopeLineage.walk s.val.parents (ScopeLineage.depth s op) (some parent) with
    | none => none
    | some path => if path.any (fun x=>Pure.slCycle (x == key)) then none else some (key,parent)

theorem installed (s : ScopeLineage.Valid) (op : ScopeLineage.Change) (index child g : Nat)
    (wrote : edgeWrite s op = some (child,g)) :
    ScopeLineage.requested s.val op = some (child,g) ∧
    (ScopeLineage.step index s op).val.parents child = some g := by
  cases req : ScopeLineage.requested s.val op with
  | none => simp [edgeWrite,req] at wrote
  | some pair =>
    rcases pair with ⟨k,p⟩
    cases w : ScopeLineage.walk s.val.parents (ScopeLineage.depth s op) (some p) with
    | none => simp [edgeWrite,req,w] at wrote
    | some xs =>
      by_cases rejected : xs.any (fun x=>Pure.slCycle (x == k)) = true
      · have no : edgeWrite s op = none := by simp only [edgeWrite,req,w,ite_eq_left rejected]
        rw [no] at wrote; contradiction
      · have yes : edgeWrite s op = some (k,p) := by simp only [edgeWrite,req,w,ite_eq_right rejected]
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (yes.symm.trans wrote))
        simp only [ScopeLineage.step,ScopeLineage.change,req,w,ite_eq_right rejected,ScopeLineage.replace,ite_true,true_and]

structure Existing where
  generation : Nat
  handle : Nat

def bindOp (existing : Option Existing) (child g : Nat) : ScopeLineage.Change :=
  match existing with | none => .bind child g | some b => .rebind b.handle g

/-- Reconstruct the registry read after retain. A missing scope is handled by
    hasScope. The binding table selects between a new link and its stored closure. -/
noncomputable def realize (q : Read) (s : ScopeLineage.Valid) (scope : Option Nat) (existing : Option Existing) : Read :=
  {q with
    hasScope := scope.isSome
    atBind := existing.map (·.generation)
    linkOK := ((do
      let c ← scope
      let (_,g) ← DelegationPreset.retain q.attempts
      edgeWrite s (bindOp existing c g)) : Option (Nat × Nat)).isSome}

theorem realized_link (q : Read) (r : Request) (a : Agent) (history : List ScopeLineage.Change)
    (existing : Option Existing) (g : Nat)
    (origin : ∀ b, existing = some b → ∃ p, history[b.handle]? = some (.bind a.scope p))
    (hit : .parentLink a.scope g ∈
      (select r a (realize q (ScopeLineage.replay 0 ScopeLineage.initial history) (some a.scope) existing)).effects) :
    let state := ScopeLineage.replay 0 ScopeLineage.initial history
    let op := bindOp existing a.scope g
    edgeWrite state op = some (a.scope,g) ∧
      (ScopeLineage.step history.length state op).val.parents a.scope = some g ∧
      (existing.map (·.generation)) ≠ some g ∧ q.boundary.opened = none ∧ q.boundary.last = 0 := by
  obtain ⟨early,_,⟨record,lease⟩,_,different,passed,_⟩ := (link_exact ..).mp hit
  change DelegationPreset.retain q.attempts = some (record,g) at lease
  simp [realize,lease] at passed
  let state := ScopeLineage.replay 0 ScopeLineage.initial history
  cases h : edgeWrite state (bindOp existing a.scope g) with
  | none => change edgeWrite (ScopeLineage.replay 0 ScopeLineage.initial history) _ = none at h; simp [h] at passed
  | some pair =>
    rcases pair with ⟨child,parent⟩
    obtain ⟨req,written⟩ := installed _ _ history.length _ _ h
    have ids : child = a.scope ∧ parent = g := by
      cases ex : existing with
      | none =>
        cases prev : state.val.parents a.scope <;> simp [bindOp,ex,ScopeLineage.requested,Pure.slExisting,prev] at req
        exact ⟨req.1.symm,req.2.symm⟩
      | some b =>
        cases handle : state.val.handles b.handle with
        | none => simp [bindOp,ex,ScopeLineage.requested,handle] at req
        | some k =>
          simp [bindOp,ex,ScopeLineage.requested,handle] at req
          obtain ⟨p,minted⟩ := ScopeLineage.source_handle_origin history b.handle k handle
          obtain ⟨p',minted'⟩ := origin _ ex
          rw [minted'] at minted
          simp at minted
          exact ⟨req.1.symm.trans minted.1.symm,req.2.symm⟩
    obtain ⟨scopeEq,genEq⟩ := ids
    subst child; subst parent
    exact ⟨h,written,different,((blank_exact _).mp early).1,((blank_exact _).mp early).2⟩

/-- Scope-parent operations and the preset registry's own binding records.
    Removing a record does not delete the scope module's parent pointer. -/
structure Book where
  history : List ScopeLineage.Change := []
  entries : Nat → Option Existing := fun _=>none

inductive Operation
  | bindAgent (scope generation : Nat)
  | released (scope : Nat)
  | otherLink (op : ScopeLineage.Change)

/-- Trace of operations that reach the registry bind/join or its disposer.
    Calls using a missing scope have already stopped before this point. -/
noncomputable def bookStep (b : Book) : Operation → Book
  | .otherLink op => {b with history := b.history ++ [op]}
  | .released scope => {b with entries := fun k=>if k = scope then none else b.entries k}
  | .bindAgent scope g =>
    let old := b.entries scope
    if old.map (·.generation) = some g then b else
    let op := bindOp old scope g
    let history := b.history ++ [op]
    match edgeWrite (ScopeLineage.replay 0 ScopeLineage.initial b.history) op with
    | none => {b with history}
    | some _ =>
      let h := (old.map (·.handle)).getD b.history.length
      ⟨history,fun k=>if k = scope then some ⟨g,h⟩ else b.entries k⟩

def OwnsHandles (b : Book) :=
  ∀ k e, b.entries k = some e → ∃ p, b.history[e.handle]? = some (.bind k p)

private theorem extend_handle (xs : List ScopeLineage.Change) (op : ScopeLineage.Change) (i : Nat) (v : ScopeLineage.Change)
    (hit : xs[i]? = some v) : (xs ++ [op])[i]? = some v := by
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]

theorem preserved_handles (b : Book) (op : Operation) (ok : OwnsHandles b) : OwnsHandles (bookStep b op) := by
  intro k e live
  cases op with
  | otherLink op =>
    obtain ⟨p,hit⟩ := ok _ _ live
    exact ⟨p,extend_handle _ op _ _ hit⟩
  | released key =>
    by_cases eq : k = key
    · simp [bookStep,eq] at live
    · exact ok _ _ (by simpa [bookStep,eq] using live)
  | bindAgent key g =>
    by_cases same : (b.entries key).map (·.generation) = some g
    · simpa only [bookStep,same,ite_true] using ok _ _ (by simpa [bookStep,same] using live)
    · cases w : edgeWrite (ScopeLineage.replay 0 ScopeLineage.initial b.history) (bindOp (b.entries key) key g) with
      | none =>
        obtain ⟨p,hit⟩ := ok _ _ (by simpa [bookStep,same,w] using live)
        exact ⟨p,by simpa [bookStep,same,w] using extend_handle _ (bindOp (b.entries key) key g) _ _ hit⟩
      | some pair =>
        by_cases eq : k = key
        · subst k
          have added : bookStep b (.bindAgent key g) =
              ⟨b.history ++ [bindOp (b.entries key) key g],
               fun k=>if k = key then some ⟨g,((b.entries key).map (·.handle)).getD b.history.length⟩ else b.entries k⟩ := by
            simp [bookStep,same,w]
          rw [added] at live ⊢
          simp only [ite_true,Option.some.injEq] at live
          subst e
          cases old : b.entries key with
          | none => exact ⟨g,by simp [bindOp]⟩
          | some prev =>
            obtain ⟨p,hit⟩ := ok _ _ old
            exact ⟨p,extend_handle _ _ _ _ hit⟩
        · obtain ⟨p,hit⟩ := ok _ _ (by simpa [bookStep,same,w,eq] using live)
          exact ⟨p,by simpa [bookStep,same,w] using extend_handle _ (bindOp (b.entries key) key g) _ _ hit⟩

theorem registry_handles (ops : List Operation) : OwnsHandles (ops.foldl bookStep {}) := by
  have general (b : Book) (h : OwnsHandles b) : OwnsHandles (ops.foldl bookStep b) := by
    induction ops generalizing b with
    | nil => exact h
    | cons op os ih => exact ih _ (preserved_handles _ _ h)
  exact general {} (by simp [OwnsHandles])

theorem web_registry_rebind (ops : List Operation) (env : Env) (r : Request) (q : Agent → Read) (scope g : Nat) :
    let b := ops.foldl bookStep {}
    let state := ScopeLineage.replay 0 ScopeLineage.initial b.history
    let read := fun a=>realize (q a) state (some a.scope) (b.entries a.scope)
    .parentLink scope g ∈ (web env r read).effects →
    (env.owner = true ∨ (r.sid.isEmpty = false ∧ env.available = true ∧ permittedAt env.rules action 0 (session r.sid))) ∧
    ∃ a, env.lookup r.sid = some a ∧ scope = a.scope ∧ (q a).boundary.opened = none ∧ (q a).boundary.last = 0 ∧
      (ScopeLineage.step b.history.length state (bindOp (b.entries scope) scope g)).val.parents scope = some g := by
  dsimp only
  intro hit
  obtain ⟨_,grant,a,lookup,scopeEq,early,last,_⟩ := web_link_authority _ _ _ _ _ hit
  subst scope
  cases original : admitted env r with
  | none => simp [web,original] at hit
  | some t =>
    have found := ((admission_iff ..).mp original).2.2
    have equal := Option.some.inj (found.symm.trans lookup)
    subst t
    have occurred := realized_link (q a) r a _ _ g (fun e he=>registry_handles ops a.scope e he)
      (by simpa [web,original] using hit)
    exact ⟨grant,a,lookup,rfl,early,last,occurred.2.1⟩

/-- From a real seat request and the gateway argument array to the new parent
    pointer. Both descriptor modes use the same proof. Registration history
    supplies the binding closure for this exact scope. -/
theorem seat_gateway_parent (busy uiBlank : Bool) (staged sid shown : Option String) (r : Request)
    (sent : seatRequest busy staged sid uiBlank shown = some r)
    (reg : DescriptorRegistry.State GatewayApply.Definition) (src : String → Option GatewayApply.Definition)
    (t : HttpRouting.Tables) (base : HttpRouting.Access) (peer : HttpRouting.Peer) (order strict : Bool) (ty : Nat)
    (host : GatewayApply.Host) (agents : String → Option Nat) (byRef : Nat → Agent) (q : Agent → Read)
    (ops : List Operation) (p : GatewayApply.Prepared) (scope g : Nat) :
    let mode := if strict then "strict" else "src-json"
    let access := webAccess base order
    let b := ops.foldl bookStep {}
    let state := ScopeLineage.replay 0 ScopeLineage.initial b.history
    let read := fun a=>realize (q a) state (some a.scope) (b.entries a.scope)
    let chk := GatewayApply.checked (endpoint mode ty) access (wireEntries r)
    DescriptorRegistry.resolve reg src action = some (endpoint mode ty) →
    GatewayApply.invocation reg src t access ⟨peer,action,wireArgs r⟩ (webHost host ty agents) false = some p →
    .parentLink scope g ∈ (applied p byRef read).effects →
    staged = some r.name ∧ sid = some r.sid ∧ uiBlank = true ∧ base.liveAtPrepare peer = true ∧
      (t.role peer = "owner" ∨ (r.sid.isEmpty = false ∧ base.available peer chk = true ∧
        permittedAt (base.bindings peer chk) action 0 (session r.sid))) ∧
      ∃ obj, agents r.sid = some obj ∧ scope = (byRef obj).scope ∧ (q (byRef obj)).boundary.opened = none ∧
        (q (byRef obj)).boundary.last = 0 ∧
        (ScopeLineage.step b.history.length state (bindOp (b.entries scope) scope g)).val.parents scope = some g := by
  dsimp only
  intro defn invoked hit
  obtain ⟨_,stage,id,ui,_⟩ := (seat_exact ..).mp sent
  obtain ⟨live,auth,obj,which,argv,target,early,last,_⟩ := gateway_link _ _ _ _ _ r _ _ order _ _ _ _ _ _ _
    defn (web_values strict ty r) (by cases strict <;> rfl) invoked hit
  subst scope
  have edge := realized_link (q (byRef obj)) ⟨"",r.name⟩ (byRef obj) _ _ g
    (fun e he=>registry_handles ops _ e he) (by simpa [applied,argv] using hit)
  exact ⟨stage,id,ui,live,auth,obj,which,rfl,early,last,edge.2.1⟩

end HarnessSecurity.PresetSwitch
