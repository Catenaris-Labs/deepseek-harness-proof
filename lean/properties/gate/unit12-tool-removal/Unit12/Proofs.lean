import Unit12.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit12

theorem removal_keeps_review_environment (s : RegistryState) :
    (removeTools s).projectionsAvailable = s.projectionsAvailable ∧
    (removeTools s).preset = s.preset ∧ (removeTools s).turn = s.turn := by
  exact ⟨rfl, rfl, rfl⟩

theorem removed_bash_cannot_dispatch (s : RegistryState) (active : s.turn = .active) :
    finishAllowedReview (removeTools s) .bash = .unknownTool := by
  simp [finishAllowedReview, removeTools, mayStart, active]

theorem remaining_tool_can_dispatch (s : RegistryState) (tool : RegisteredTool)
    (active : s.turn = .active) (remaining : tool ≠ .bash) :
    finishAllowedReview (removeTools s) tool = .ran := by
  simp [finishAllowedReview, removeTools, mayStart, active, remaining]

theorem projection_withdrawal_closes_turn (s : RegistryState) :
    (withdrawProjections s).turn = .disposed ∧ mayStart (withdrawProjections s) = false := by
  exact ⟨rfl, rfl⟩

theorem late_review_cannot_dispatch_after_withdrawal (s : RegistryState) (tool : RegisteredTool) :
    finishAllowedReview (withdrawProjections s) tool = .cancelled := by
  simp [finishAllowedReview, withdrawProjections, mayStart]

theorem registrations_alone_preserve_turn (s : RegistryState) (n : Nat) :
    ((List.replicate n Change.removeRegistration).foldl change s).turn = s.turn := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, change, removeTools] using ih (removeTools s)

theorem disposed_turn_stays_closed (s : RegistryState) (events : List Change) (closed : s.turn = .disposed) :
    mayStart (events.foldl change s) = false := by
  induction events generalizing s with
  | nil => simp [mayStart, closed]
  | cons e rest ih => apply ih; cases e <;> simp [change, removeTools, withdrawProjections, closed]

/-- Disposing the turn and removing a single registration have distinct outcomes. -/
def sharedRefinement (s : RegistryState) : Smh.FnRefinement
    (Model.afterRemoval (mayStart s)) (fun t => finishAllowedReview s t) where
  input := fun t => !(t = .bash && !s.bashAvailable)
  output := fun o => if o = "ran" then .ran else if o = "cancelled" then .cancelled else .unknownTool
  agrees := by
    intro x
    cases s with | mk a b t p => cases a <;> cases t <;> cases x <;> rfl

/-- Dropping the registration only removes that tool. Service disposal closes
    every tool slot, including slots still present in the registry. -/
def availabilityRefinement (t : RegisteredTool) : Smh.Refinement
    (⟨{},change⟩ : Smh.Machine RegistryState Change)
    (Model.firstDecision (α := Unit) none) where
  state s := if finishAllowedReview s t = .ran then none else some ()
  event | .withdrawService => some () | .removeRegistration => if t = .bash then some () else none
  init := by cases t <;> rfl
  step s e := by
    obtain ⟨available,projections,turn,preset⟩ := s
    cases t <;> cases turn <;> cases available <;> cases e <;> rfl

def providerRegistration (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol {} (fun e => .signal k (Model.SurfaceOp.registration e))) Model.registration :=
  Model.surfaceProjection k _ Model.CallSurface.registration Model.SurfaceOp.registration (rfl) (by intros; rfl)

theorem providerRegistrationMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks ((providerRegistration k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

def providerRegistrationExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine Model.registration :=
  Model.registrationsChannel.project k

theorem availabilityRefinementInHost (t : RegisteredTool) :
    Model.HostSubstitution (availabilityRefinement t) :=
  Model.substituteInHost _

theorem providerRegistrationInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (providerRegistrationExecution k)) :=
  Model.replayInHost _

end Unit12
