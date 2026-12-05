import CordisGateway
import «CordisInvokeProgram.types»

namespace HarnessSecurity.CordisInvoke
open Lean CordisGateway GeneratedCordisGateway

/-- Nonnegative identities represent wrappers. The missing map entry projects
    to -1 when comparing two JS references. Each fresh wrapper has an identity independent of the raw function
    it closes over. A slot map is local to a single run object. -/
abbrev Slots := String → Option Nat

inductive Edit where
  | register (name : Option String) (callable : Bool) (wrapper : Nat)
  | release (name : String) (wrapper : Nat)

def install (name : Option String) (callable : Bool) :=
  Pure.ciRegister name.isSome (name.getD "" == "") callable

def edit (slots : Slots) : Edit → Slots
  | .register name callable ref => fun k =>
    if install name callable && name == some k then some ref else slots k
  | .release name ref => fun k =>
    if name == k && Pure.ciRelease (((slots k).map Int.ofNat).getD (-1)) ref then none else slots k

theorem registration_iff (name : Option String) (callable : Bool) :
    install name callable = true ↔ (∃ k, name = some k ∧ k ≠ "") ∧ callable = true := by
  cases name <;> simp [install,Pure.ciRegister]

theorem old_disposer_preserves (slots : Slots) (k : String) (old current : Nat)
    (now : slots k = some current) (distinct : current ≠ old) :
    edit slots (.release k old) k = some current := by simp [edit,Pure.ciRelease,now,distinct]

/-- Induction over real set/delete observations from a single initially empty
    run. A surviving wrapper must have been installed at this name. -/
theorem registered_origin (events : List Edit) (k : String) (ref : Nat)
    (now : events.foldl edit (fun _ => none) k = some ref) :
    ∃ before after_, events = before ++ .register (some k) true ref :: after_ ∧ k ≠ "" := by
  suffices general : ∀ (xs : List Edit) (s : Slots), xs.foldl edit s k = some ref →
      s k = some ref ∨ ∃ a b, xs = a ++ .register (some k) true ref :: b ∧ k ≠ "" by
    simpa using general events (fun _ => none) now
  intro xs
  induction xs with
  | nil => simp
  | cons e rest ih =>
    intro s got
    rcases ih (edit s e) got with head | ⟨a,b,eq,valid⟩
    · cases e with
      | release name id =>
        simp only [edit] at head
        split at head <;> simp_all
      | register name fn id =>
        simp only [edit] at head
        split at head
        next cond =>
          obtain ⟨allowed,same⟩ := Bool.and_eq_true_iff.mp cond
          obtain ⟨⟨n,eq,nonempty⟩,rfl⟩ := (registration_iff ..).mp allowed
          have named : name = some k := beq_iff_eq.mp same
          rw [eq] at named
          cases named
          cases head
          exact Or.inr ⟨[],rest,by simp [eq],nonempty⟩
        next => exact Or.inl head
    · exact Or.inr ⟨e::a,b,by simp [eq],valid⟩

structure Run where
  id : String
  slots : Slots
abbrev Registry := String → Option (Option Run)

structure Input where
  plugin : String
  run : String
  methodName : String
  payload : Json

structure Call extends Input where
  wrapper : Nat

/-- Observe handler entry, before the first await and before any result
    cloning or failure reporting. Function references are compared by identity. -/
def choose (reg : Registry) (q : Input) : Except String Call := Id.run do
  let plugin := reg q.plugin
  let active := plugin.join
  let wrapper := active.bind (fun run => run.slots q.methodName)
  let reason := Pure.ciReason plugin.isSome active.isSome ((active.map Run.id).getD "") q.run wrapper.isSome
  if reason = "call" then
    if let some id := wrapper then return .ok ⟨q,id⟩
  return .error reason

theorem call_iff (reg : Registry) (q : Input) (c : Call) :
    choose reg q = .ok c ↔ ∃ run ref, reg q.plugin = some (some run) ∧ run.id = q.run ∧
      run.slots q.methodName = some ref ∧ c = ⟨q,ref⟩ := by
  cases h : reg q.plugin with
  | none => simp [choose,h,Pure.ciReason]
  | some value =>
    cases value with
    | none => simp [choose,h,Pure.ciReason]
    | some run =>
      cases hs : run.slots q.methodName <;> by_cases same : run.id = q.run <;>
        simp [choose,h,hs,Pure.ciReason,same,eq_comm]

/-- A call on a run whose method table starts empty is attributable to a
    successful registration within this run's edit history. -/
theorem call_registration (reg : Registry) (q : Input) (c : Call)
    (history : Run → List Edit)
    (built : ∀ active, reg q.plugin = some (some active) →
        active.slots = (history active).foldl edit (fun _ => none))
    (hit : choose reg q = .ok c) :
    ∃ active before after_, reg q.plugin = some (some active) ∧ active.id = q.run ∧
      history active = before ++ .register (some q.methodName) true c.wrapper :: after_ ∧ q.methodName ≠ "" := by
  obtain ⟨active,ref,found,same,slot,rfl⟩ := (call_iff ..).mp hit
  rw [built active found] at slot
  obtain ⟨before,after_,origin,name⟩ := registered_origin _ _ _ slot
  exact ⟨active,before,after_,found,same,origin,name⟩

/-- The supplied outcome is the result of the selected wrapper, including its
    result clone. Error reporting is assumed to return normally. -/
def complete (reg : Registry) (q : Input) (reply : Call → Option Json) : List Call × Except String Json :=
  match choose reg q with
  | .error reason => ([],.error reason)
  | .ok c => ([c],(reply c).elim (.error "handler-error") Except.ok)

theorem single_entry (reg : Registry) (q : Input) (reply : Call → Option Json) (c : Call) :
    c ∈ (complete reg q reply).1 ↔ choose reg q = .ok c ∧ (complete reg q reply).1 = [c] := by
  cases h : choose reg q with
  | error reason => simp [complete,h]
  | ok call => simp [complete,h,eq_comm]

def fromPacket (reg : Registry) (p : GatewayApply.Prepared) : Option Call := do
  let [.json (.str plugin),.json (.str run),.json (.str methodName),.json payload] := p.args | none
  (choose reg ⟨plugin,run,methodName,payload⟩).toOption

/-- Recover the three unchanged selectors and the decoded payload from the
    same HTTP request that led to this registered handler. -/
theorem web_handler_origin (l : Login) (carrier : HttpRouting.Carrier) (s : Setup)
    (http : HttpRouting.Request) (typeId : Nat) (p : GatewayApply.Prepared) (reg : Registry) (c : Call)
    (selected : mounted s .invoke CordisJson.decode typeId)
    (entry : fromWeb l carrier s http .invoke = some p) (called : fromPacket reg p = some c) :
    s.tables.role p.request.peer = "owner" ∧ p.member = "invoke" ∧
    (∃ run, reg c.plugin = some (some run) ∧ run.id = c.run ∧ run.slots c.methodName = some c.wrapper) ∧
    CordisJson.Safe c.payload ∧ ∃ peer raw input,
      HttpRouting.dispatch l.delivery carrier s.tables http = some (.ordinary peer (action .invoke) raw) ∧
      (raw.getObjVal? "pluginId").toOption = some (.str c.plugin) ∧
      (raw.getObjVal? "pluginRunId").toOption = some (.str c.run) ∧
      (raw.getObjVal? "method").toOption = some (.str c.methodName) ∧
      (raw.getObjVal? "args").toOption = some input ∧ CordisJson.decode input = some c.payload := by
  obtain ⟨owner,methodName,_,_⟩ := credential_to_service l carrier s http _ _ typeId p selected entry
  refine ⟨owner,methodName,?_⟩
  unfold fromPacket at called
  split at called
  next plugin run name payload args =>
    cases decision : choose reg ⟨plugin,run,name,payload⟩ with
    | error e => simp [decision,Except.toOption] at called
    | ok call =>
      simp [decision,Except.toOption] at called
      subst c
      obtain ⟨active,ref,found,same,registered,rfl⟩ := (call_iff ..).mp decision
      refine ⟨⟨active,found,same,registered⟩,?_⟩
      cases route : HttpRouting.dispatch l.delivery carrier s.tables http with
      | none => simp [fromWeb,route] at entry
      | some target =>
        cases target with
        | exact | reply => simp [fromWeb,route] at entry
        | ordinary peer ep raw =>
          by_cases endpoint : ep = action .invoke <;> simp [fromWeb,route,endpoint] at entry
          subst ep
          obtain ⟨_,safe,input,source,decoded⟩ := invoke_payload_origin s typeId peer raw p payload
            selected entry (by simp [args])
          refine ⟨safe,peer,raw,input,rfl,?_,?_,?_,source,decoded⟩
          · exact invoke_selector_origin s typeId peer raw p _ _ 0 (by simp) selected entry (by simp [args])
          · exact invoke_selector_origin s typeId peer raw p _ _ 1 (by simp) selected entry (by simp [args])
          · exact invoke_selector_origin s typeId peer raw p _ _ 2 (by simp) selected entry (by simp [args])
  next => contradiction

abbrev Histories := String → Option (Option (String × List Edit))

def replay (h : Histories) : Registry := fun plugin =>
  (h plugin).map (Option.map fun (id,events) => ⟨id,events.foldl edit (fun _ => none)⟩)

/-- When the run is reconstructed from its stock initially empty handler map,
    the selected wrapper has an actual registration in that run's own history. -/
theorem web_registration_origin (l : Login) (carrier : HttpRouting.Carrier) (s : Setup)
    (http : HttpRouting.Request) (typeId : Nat) (p : GatewayApply.Prepared) (h : Histories) (c : Call)
    (selected : mounted s .invoke CordisJson.decode typeId)
    (entry : fromWeb l carrier s http .invoke = some p) (called : fromPacket (replay h) p = some c) :
    s.tables.role p.request.peer = "owner" ∧ CordisJson.Safe c.payload ∧
      ∃ before after_, h c.plugin = some (some (c.run,
        before ++ .register (some c.methodName) true c.wrapper :: after_)) ∧ c.methodName ≠ "" := by
  obtain ⟨owner,_,⟨run,found,same,slot⟩,safe,_⟩ := web_handler_origin l carrier s http typeId p _ c selected entry called
  refine ⟨owner,safe,?_⟩
  cases record : h c.plugin with
  | none => simp [replay,record] at found
  | some value =>
    cases value with
    | none => simp [replay,record] at found
    | some data =>
      obtain ⟨id,events⟩ := data
      simp [replay,record] at found
      subst run
      obtain ⟨before,after_,origin,nonempty⟩ := registered_origin events _ _ slot
      exact ⟨before,after_,by simp [← same,origin],nonempty⟩

end HarnessSecurity.CordisInvoke
