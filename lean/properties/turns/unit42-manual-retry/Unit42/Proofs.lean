import Unit42.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit42

theorem stop_first (code : String) : settle (settle .active .stopped) (.failed code) = .stopped := rfl

theorem failure_first (code : String) : settle (settle .active (.failed code)) .stopped = .failed code := rfl

theorem stopped_not_eligible : manual .stopped = false := rfl

theorem completed_not_eligible : manual .completed = false := rfl

theorem timeout_eligible : manual (.failed "TIMEOUT") = true := by decide

theorem retry_ending_iff (s : Facts) (seq : Nat) (phase : RetryPhase) :
    (applyJournal s seq (.endTurn phase)).ending = some seq ↔
      s.admitted = true ∧ s.failedAttempt = true ∧ manual phase = true := by
  cases a : s.admitted <;> cases b : s.failedAttempt <;> cases c : manual phase <;>
    simp [applyJournal, a, b, c]

theorem new_step_invalidates_old_failure (s : Facts) (seq : Nat) (phase : RetryPhase) :
    (applyJournal (applyJournal s seq .stepStart) (seq + 1) (.endTurn phase)).ending = none := by simp [applyJournal]

theorem duplicate_retry_admits_at_most_once (s : Session) (a b : String) :
    requestRetry (requestRetry s a) b = requestRetry s a := by
  by_cases h : manual s.phase = true
  · simp only [requestRetry, h, ite_true]
    rfl
  · simp [requestRetry, h]

theorem recorded_retry_is_read_only_in_any_phase (s : RetryLog) (id : Model.PromptRequestId) (phase : RetryPhase)
    (recorded : id ∈ s.receipts) :
    let later := { s with session.phase := phase }
    submit later id = (later, true) := by simp [submit, recorded]

/-- A terminal turn ignores later attempts to resettle it. -/
def sharedRefinement (p : RetryPhase) : Smh.FnRefinement
    (Model.terminalChoice (decide (p = .active)) p) (settle p) where
  input := id
  output := id
  agrees := by
    intro x
    simp [settle, Model.terminalChoice]

def terminalRefinement : Smh.Refinement (⟨.active,settle⟩ : Smh.Machine RetryPhase RetryPhase)
    (Model.firstDecision (α := RetryPhase) none) where
  state := endingChoice
  event := endingChoice
  init := rfl
  step s e := by cases s <;> cases e <;> rfl

theorem stop_discards_uncommitted_proposals (s : Model.SessionState) (k : Model.CardOccurrence)
    (openAttempt : (s.surfaces k).stream.phase = .open) :
    let cut := Model.sessionMachine.runFrom s [.stop k,.signal k (.stream .retry),.signal k (.stream .run)]
    (cut.surfaces k).stream.executed = (s.surfaces k).stream.executed ∧
      (cut.surfaces k).stream.pending = [] := by
  simp [Model.sessionMachine,Smh.Machine.runFrom,Model.sessionStep,Model.surfaceStep,Model.putAt,
    Model.closeSurface,Model.streamBuffer,openAttempt]

def retryBuffer (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol {} (fun e => .signal k (Model.SurfaceOp.stream e))) Model.streamBuffer :=
  Model.surfaceProjection k _ Model.CallSurface.stream Model.SurfaceOp.stream (rfl) (by intros; rfl)

theorem retryBufferMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks ((retryBuffer k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

def retryBufferExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine Model.streamBuffer :=
  Model.attemptChannel.project k

theorem terminalRefinementInHost :
    Model.HostSubstitution (terminalRefinement) :=
  Model.substituteInHost _

theorem retryBufferInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (retryBufferExecution k)) :=
  Model.replayInHost _

end Unit42
