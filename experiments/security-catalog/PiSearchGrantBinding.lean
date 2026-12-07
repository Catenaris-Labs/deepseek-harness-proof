import PiSearchGrant

namespace HarnessSecurity.PiSearchGrantBinding
open PiInvocation PiStockSession PiPendingTools PiSearchGrant

inductive Change
  | bind (runtime session : Nat)
  | invalidate (runtime : Nat) (message : Option String)
  deriving DecidableEq, Repr

structure Binding where
  session : Option Nat := none
  stale : Bool := false
  deriving DecidableEq, Repr

/-- Observe one runtime identity. bindCore captures the receiver of
    AgentSession._bindExtensionCore. invalidate never installs a setter. -/
def step (runtime : Nat) (b : Binding) : Change → Binding
  | .bind rt session => if rt = runtime then {b with session := some session} else b
  | .invalidate rt msg => if rt = runtime then
      {b with stale := b.stale || !(msg.getD PiSearchGrantSource.defaultStale).isEmpty} else b

def owner (runtime : Nat) (changes : List Change) := changes.foldl (step runtime) {}

def usable (b : Binding) := if b.stale then none else b.session

theorem unrelated_rebind (runtime other session : Nat) (xs : List Change) (distinct : other ≠ runtime) :
    owner runtime (xs ++ [.bind other session]) = owner runtime xs := by simp [owner,step,distinct]

theorem invalidate_excludes (runtime : Nat) (xs later : List Change) (msg : Option String)
    (closed : (msg.getD PiSearchGrantSource.defaultStale).isEmpty = false) :
    usable (owner runtime (xs ++ .invalidate runtime msg :: later)) = none := by
  have retained (b : Binding) (stale : b.stale = true) :
      (later.foldl (step runtime) b).stale = true := by
    induction later generalizing b with
    | nil => exact stale
    | cons e rest ih =>
      apply ih
      cases e <;> simp [step,stale] <;> split <;> simp [stale]
  have final : (owner runtime (xs ++ .invalidate runtime msg :: later)).stale = true := by
    simp only [owner,List.foldl_append,List.foldl_cons]
    exact retained _ (by simp [step,closed])
  simp [usable,final]

theorem bound_receiver (runtime session : Nat) (xs : List Change)
    (live : (owner runtime xs).stale = false) :
    usable (owner runtime (xs ++ [.bind runtime session])) = some session := by
  simp [usable,owner,step] at live ⊢
  exact live

structure Heap where
  agentState : Nat → Nat
  current : Nat → Live

/-- Read the receiver from the runtime's latest live binding. Extension API
    construction, registry selection and the bound runtime can have different
    lifetimes. The receiver's current state is sampled at the assignment. -/
def issue (runtime : Nat) (xs : List Change) (heap : Heap) (cfg : Config) (s : Session)
    (r : Registration) (o : PiStockRead.Origin) (c : Call) (g : Gates) (codec : Codec)
    (ready : Bool) (x : Live) (fields : Nat → Query) (p : Path) := do
  let sid ← usable (owner runtime xs)
  let dest : Receiver := ⟨sid,heap.agentState sid,heap.current sid⟩
  dispatch cfg s r o c g codec ready dest x fields p

theorem assignment_authority (runtime : Nat) (xs : List Change) (heap : Heap) (cfg : Config)
    (s : Session) (r : Registration) (o : PiStockRead.Origin) (c : Call) (g : Gates) (codec : Codec)
    (ready : Bool) (h : Host) (x : Live) (fields : Nat → Query) (p : Path) (w : Store)
    (sent : issue runtime xs heap cfg s r o c g codec ready x fields p = some w) :
    usable (owner runtime xs) = some w.session ∧ w.agentState = heap.agentState w.session ∧
    ∃ e, (observe cfg s r.extra o c g codec ready h).entry = some e ∧
      PiBuiltinDispatch.Authorized cfg s r.extra o c g codec e r.tool ∧
      hits x (fields e.args) ≠ [] ∧
      ∀ t ∈ w.tools,
        let dst := (heap.current w.session).catalog
        registry dst.cfg dst.all t.name = some t ∧ canActivate dst.cfg (registry dst.cfg dst.all) t.name = true ∧
        (t.name ∈ names x.state ∨ (t.name ∈ hits x (fields e.args) ∧ t.name ∈ x.catalog.keys ∧
          (x.catalog.cfg.exposure t.name = "codemode" ∨ x.catalog.cfg.exposure t.name = "deferred"))) := by
  obtain ⟨sid,binding,rest⟩ := Option.bind_eq_some_iff.mp sent
  let dest : Receiver := ⟨sid,heap.agentState sid,heap.current sid⟩
  obtain ⟨e,entry,auth,hit,eq⟩ := invocation_store cfg s r o c g codec ready h dest x fields p w rest
  subst w
  exact ⟨binding,rfl,e,entry,auth,hit,fun t member => stored_tool dest x (fields e.args) t member⟩

/-- Issuance after binding the captured runtime to this session, allowing
    arbitrary subsequent bindings of other runtimes and invalidations. -/
theorem same_session (runtime session : Nat) (xs later : List Change) (heap : Heap)
    (cfg : Config) (s : Session) (r : Registration) (o : PiStockRead.Origin) (c : Call)
    (g : Gates) (codec : Codec) (ready : Bool) (x : Live) (fields : Nat → Query) (p : Path)
    (w : Store) (noReplacement : ∀ rt other, Change.bind rt other ∈ later → rt = runtime → other = session)
    (sent : issue runtime (xs ++ .bind runtime session :: later) heap cfg s r o c g codec ready x fields p = some w) :
    w.session = session ∧ w.agentState = heap.agentState session := by
  have keep (b : Binding) (bound : b.session = some session) :
      (later.foldl (step runtime) b).session = some session := by
    clear sent
    induction later generalizing b with
    | nil => exact bound
    | cons event rest ih =>
      apply ih (fun rt other mem => noReplacement rt other (List.mem_cons_of_mem _ mem))
      cases event with
      | bind rt other =>
        by_cases same : rt = runtime
        · have eq := noReplacement rt other (by simp) same
          simp [step,same,eq]
        · simp [step,same,bound]
      | invalidate rt msg => by_cases same : rt = runtime <;> simp [step,same,bound]
  obtain ⟨sid,live,issued⟩ := Option.bind_eq_some_iff.mp sent
  have bound : (owner runtime (xs ++ .bind runtime session :: later)).session = some session := by
    simp only [owner,List.foldl_append,List.foldl_cons]
    exact keep _ (by simp [step])
  have sidEq : sid = session := by
    unfold usable at live
    split at live
    · cases live
    · exact Option.some.inj (live.symm.trans bound)
  obtain ⟨e,_,rest⟩ := Option.bind_eq_some_iff.mp issued
  obtain ⟨_,_,effect⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,_,_,_,_,_,eq⟩ := (body_iff ..).mp effect
  subst w
  exact ⟨sidEq,congrArg heap.agentState sidEq⟩

def fromFile (runtime : Nat) (changes : List Change) (heap : Heap) (cfg : Config) (s : Session)
    (r : Registration) (initial : List String) (newActive : String → Bool) (parts : List (List Char))
    (present nonempty : Bool) (fresh : Lean.Json) (uuid : Nat → String) (fuel : Nat)
    (route : PiRestoredResources.Route) (c : Call) (g : Gates) (codec : Codec) (ready : Bool)
    (x : Live) (fields : Nat → Query) (p : Path) := do
  let disk ← PiRestoredResources.opened parts present nonempty fresh uuid
  let back ← PiRestoredResources.branch disk fuel
  let origin := PiRestoredResources.origin (PiRestoredResources.policy cfg s r.extra newActive) initial back.reverse route
  issue runtime changes heap cfg s r origin c g codec ready x fields p

theorem restored_assignment (runtime : Nat) (changes : List Change) (heap : Heap) (cfg : Config)
    (s : Session) (r : Registration) (initial : List String) (newActive : String → Bool)
    (parts : List (List Char)) (present nonempty : Bool) (fresh : Lean.Json) (uuid : Nat → String)
    (fuel : Nat) (route : PiRestoredResources.Route) (c : Call) (g : Gates) (codec : Codec)
    (ready : Bool) (h : Host) (x : Live) (fields : Nat → Query) (p : Path) (w : Store)
    (sent : fromFile runtime changes heap cfg s r initial newActive parts present nonempty fresh uuid
      fuel route c g codec ready x fields p = some w) :
    ∃ disk back e, PiRestoredResources.opened parts present nonempty fresh uuid = some disk ∧
      PiRestoredResources.branch disk fuel = some back ∧
      let o := PiRestoredResources.origin (PiRestoredResources.policy cfg s r.extra newActive) initial back.reverse route
      (observe cfg s r.extra o c g codec ready h).entry = some e ∧
      PiBuiltinDispatch.Authorized cfg s r.extra o c g codec e r.tool ∧
      usable (owner runtime changes) = some w.session ∧ w.agentState = heap.agentState w.session ∧
      ∀ t ∈ w.tools,
        let dst := (heap.current w.session).catalog
        registry dst.cfg dst.all t.name = some t ∧ canActivate dst.cfg (registry dst.cfg dst.all) t.name = true := by
  obtain ⟨disk,opened,rest⟩ := Option.bind_eq_some_iff.mp sent
  obtain ⟨back,walk,store⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨bound,state,e,entry,auth,_,tools⟩ := assignment_authority _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ store
  exact ⟨disk,back,e,opened,walk,entry,auth,bound,state,fun t mem => ⟨(tools t mem).1,(tools t mem).2.1⟩⟩

end HarnessSecurity.PiSearchGrantBinding
