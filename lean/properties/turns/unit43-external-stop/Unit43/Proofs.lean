import Unit43.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit43

theorem cancellation_waits : result .waiting true = .pending := rfl

theorem finished_after_cancel : result .done true = .aborted := rfl

theorem finished_normally : result .done false = .success := rfl

theorem committed_effects_survive (xs : List α) (b : Body) (c : Bool) : (settle xs b c).1 = xs := rfl

theorem drained_run_ignores_late_events (s : Run) (events : List ExternalEvent) (done : s.body = .done) :
    events.foldl step s = s := by
  induction events with
  | nil => rfl
  | cons e rest ih => simpa [step, done] using ih

theorem cancellation_does_not_undo_external_write (s : Run) (x : String) (waiting : s.body = .waiting) :
    let next := [.cancel, .externalWrite x, .exit].foldl step s
    next.effects = s.effects ++ [x] ∧ result next.body next.cancelled = .aborted := by
  simp [step, waiting, result]

/-- The external body must finish before its terminal result is visible. -/
def sharedRefinement (b : Body) : Smh.FnRefinement
    (Model.drainResult (decide (b = .done))) (result b) where
  input := id
  output := fun r => match r with | none => .pending | some true => .success | some false => .aborted
  agrees := by
    intro x
    cases b <;> cases x <;> rfl

/-- The body can still write while draining. Publication follows the child phase,
    independently of the external file-effect history. -/
def drainRefinement : Smh.Refinement (⟨{},step⟩ : Smh.Machine Run ExternalEvent)
    (⟨Model.ChildPhase.running, fun p finish =>
      if finish then Model.finishChild "" p else Model.stopChild p⟩ : Smh.Machine Model.ChildPhase Bool) where
  state := asChild
  event | .exit => some true | .cancel => some false | .externalWrite _ => none
  init := rfl
  step s e := by obtain ⟨body,cancelled,xs⟩ := s; cases body <;> cases cancelled <;> cases e <;> rfl

def sessionProcessExit (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol (Model.sessionStep {} (.declare k ⟨"process",""⟩)) (fun exit : Bool => if exit then .finish k "" else .stop k))
    (⟨some .running,fun (st : Option Model.ChildPhase) (exit : Bool) => st.map (fun p =>
      if exit then Model.finishChild "" p else Model.stopChild p)⟩ : Smh.Machine _ Bool) where
  state s := (s.runs k).map Model.RunSlot.phase
  event := some
  init := by simp [Model.sessionProtocol,Model.sessionStep,Model.insertRun,Model.putAt]
  step s e := by
    cases e <;> cases h : s.runs k with
    | none => simp [Model.sessionProtocol,Model.sessionStep,Model.updateRun,Model.putAt,h]
    | some r => cases hph : r.phase <;> simp [Model.sessionProtocol,Model.sessionStep,Model.updateRun,Model.putAt,h,Model.RunSlot.stop,Model.stopChild,hph]

theorem sessionProcessExitMixed (k : Model.CardOccurrence) :
    Model.directorySlice.Tracks ((sessionProcessExit k).state) :=
  Model.directorySlice.tracks _ (fun _ => rfl)

private def sessionProcessExitDecoder (k : Model.CardOccurrence) : Model.DecoderFor (sessionProcessExit k) where
  read
    | .stop j => if j = k then some false else none
    | .finish j "" => if j = k then some true else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; cases x <;> simp

def sessionProcessExitExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution Model.directorySlice (sessionProcessExit k) (sessionProcessExitDecoder k)) :=
  Model.protocolExecutionProjection Model.directorySlice (sessionProcessExit k) (sessionProcessExitMixed k) (sessionProcessExitDecoder k)

theorem drainRefinementInHost :
    Model.HostSubstitution (drainRefinement) :=
  Model.substituteInHost _

theorem sessionProcessExitInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionProcessExitExecution k)) :=
  Model.replayInHost _

end Unit43
