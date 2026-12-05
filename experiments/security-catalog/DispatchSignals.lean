import Approval

namespace HarnessSecurity.DispatchSignals

/-- A wrapper may retain the caller's signal, or install a distinct one.
An optional value records whether a signal has fired, with its opaque reason. -/
inductive Wrapper (α : Type) where
  | original
  | replaced (reason : Option α)
deriving Repr

def Wrapper.live {α : Type} : Wrapper α → Prop
  | .original => True
  | .replaced reason => reason = none

/-- fuseToolSignals reads the replacement first if both signals already fired. -/
def initial {α : Type} (caller : Option α) : Wrapper α → Option α
  | .original => caller
  | .replaced wrapper => wrapper.orElse fun _ => caller

theorem initial_live_iff {α : Type} (caller : Option α) (w : Wrapper α) :
    (initial caller w).isSome = false ↔ caller = none ∧ w.live := by
  cases w with
  | original => cases caller <;> simp [initial, Wrapper.live]
  | replaced r => cases r <;> cases caller <;> simp [initial, Wrapper.live, Option.orElse]

/-- Events are deliveries from either input while the fused signal is in scope.
The first delivered abort latches the controller and removes both listeners. -/
def deliver {α : Type} : Option α → List α → Option α
  | some r, _ => some r
  | none, [] => none
  | none, r :: _ => some r

theorem first_reason_latched {α : Type} (before : Option α) (events suffix : List α) (r : α)
    (seen : deliver before events = some r) : deliver before (events ++ suffix) = some r := by
  cases before <;> cases events <;> simp_all [deliver]

/-- The fused signal supplies the entry guard of the existing prepare/dispatch model. -/
def stages {α : Type} (s : Approval.Stages) (caller : Option α) (w : Wrapper α) :=
  {s with abortedAtBody := (initial caller w).isSome}

def upstreamReady (s : Approval.Stages) : Prop :=
  s.ready = true ∧ s.cancelledOnEntry = false ∧ s.guardDenied = false ∧
  s.cancelledAsk = false ∧ s.cancelledLate = false ∧ s.prepareThrew = false ∧
  s.delegated = true ∧ s.found = true

theorem native_entry_iff {α : Type} (gate : String) (q : Approval.Question) (s : Approval.Stages)
    (caller : Option α) (w : Wrapper α) :
    Approval.admitsBody gate q (stages s caller w) = true ↔
      (gate = "allow" ∨ (gate = "ask" ∧ Approval.accepted q)) ∧
      upstreamReady s ∧ caller = none ∧ w.live := by
  rw [Approval.tool_body_iff]
  simp only [Approval.runnable, stages, initial_live_iff, upstreamReady]
  tauto

/-- Observation at the dispatchToolBody boundary for a found tool that returns normally.
None denotes a still-pending body; some events describes what fired by its return. -/
def returnCode {α : Type} (caller : Option α) (w : Wrapper α)
    (returned : Option (List α)) : Option String :=
  if (initial caller w).isSome then some "ABORTED_BEFORE_DISPATCH"
  else returned.map fun events => if (deliver none events).isSome then "ABORTED" else "ok"

theorem before_dispatch_iff {α : Type} (caller : Option α) (w : Wrapper α)
    (returned : Option (List α)) :
    returnCode caller w returned = some "ABORTED_BEFORE_DISPATCH" ↔
      ¬ (caller = none ∧ w.live) := by
  rw [← initial_live_iff]
  cases h : (initial caller w).isSome with
  | true => simp [returnCode, h]
  | false =>
    cases returned with
    | none => simp [returnCode, h]
    | some events => cases events <;> simp [returnCode, h, deliver]

theorem pending_has_no_result {α : Type} (caller : Option α) (w : Wrapper α)
    (h : caller = none ∧ w.live) : returnCode caller w none = none := by
  simp [returnCode, (initial_live_iff caller w).mpr h]

theorem normal_return_cancelled_iff {α : Type} (caller : Option α) (w : Wrapper α) (events : List α) :
    returnCode caller w (some events) = some "ABORTED" ↔
      caller = none ∧ w.live ∧ events ≠ [] := by
  cases h : (initial caller w).isSome with
  | false =>
    obtain ⟨c, hw⟩ := (initial_live_iff caller w).mp h
    unfold returnCode
    rw [h]
    cases events <;> simp [c, hw, deliver]
  | true =>
    have no : ¬ (caller = none ∧ w.live) := by
      intro p
      rw [(initial_live_iff caller w).mpr p] at h
      contradiction
    simp [returnCode, h]
    tauto

end HarnessSecurity.DispatchSignals
