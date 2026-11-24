import Unit18.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit18

theorem failed_attempt_does_not_dispatch (a : Attempt) (h : a.phase = .streaming) (canRetry : Bool) :
    let b := step a (.streamError canRetry)
    b.pending = [] ∧ (step b .runBatch).executed = a.executed := by
  cases canRetry <;> simp [step, h]

theorem only_complete_proposals_are_committed (a : Attempt) (h : a.phase = .streaming) (id : ProposedCallId)
    (absent : (id, true) ∉ a.pending) :
    id ∉ (step a .finish).committed := by
  simpa [step, h] using absent

theorem streaming_cannot_dispatch (a : Attempt) (h : a.phase = .streaming) :
    step a .runBatch = a := by simp [step, h]

theorem retry_preserves_user_and_executed_tools (a : Attempt) :
    (step a .retry).userMessages = a.userMessages ∧ (step a .retry).executed = a.executed := by
  cases h : a.phase <;> simp [step, h]

theorem retry_discards_failed_buffer (a : Attempt) (h : a.phase = .streaming) :
    let retry := step (step a (.streamError true)) .retry
    (step (step retry .finish) .runBatch).executed = a.executed := by
  simp [step, h]

theorem user_admitted_once_through_any_attempt_events (a : Attempt) (events : List AttemptEvent) :
    (events.foldl step a).userMessages = a.userMessages := by
  induction events generalizing a with
  | nil => rfl
  | cons event rest ih =>
    change (rest.foldl step (step a event)).userMessages = a.userMessages
    rw [ih]
    cases h : a.phase <;> cases event <;> simp [step, h]

theorem a_committed_batch_runs_at_most_once (a : Attempt) :
    step (step a .runBatch) .runBatch = step a .runBatch := by
  cases h : a.phase <;> simp [step, h]

theorem truncation_blocks_even_complete_calls (a : Attempt) (h : a.phase = .streaming) :
    (step (step a .truncate) .runBatch).executed = a.executed := by
  simp [step, h]

theorem stop_during_backoff_cancels_retry (a : Attempt) (h : a.phase = .backingOff) :
    step (step a .stop) .retry = step a .stop := by
  simp [step, h]

theorem terminal_attempts_ignore_late_events (a : Attempt) (events : List AttemptEvent)
    (closed : a.phase = .stopped ∨ a.phase = .failed ∨ a.phase = .truncated) :
    events.foldl step a = a := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
    have same : step a event = a := by
      rcases closed with h | h | h <;> cases event <;> simp [step, h]
    simpa only [List.foldl_cons, same] using ih

/-- Only complete buffered calls enter the committed batch. -/
def sharedRefinement (a : Attempt) (streaming : a.phase = .streaming) : Smh.FnRefinement
    (Model.committedCalls (α := ProposedCallId)) (fun pending => (step {a with pending} .finish).committed) where
  input := id
  output := id
  agrees := by
    intro x
    simp [step, streaming, Model.committedCalls]

def streamRefinement : Smh.Refinement (⟨{},step⟩ : Smh.Machine Attempt AttemptEvent) Model.streamBuffer where
  state := bufferView
  event e := some (bufferOp e)
  init := rfl
  step a e := by
    cases e with
    | buffer id b | streamError b =>
      cases b <;> cases h : a.phase <;>
        simp [step,bufferView,bufferOp,Model.streamBuffer,h,Model.committedCalls,List.filter_append]
    | finish | runBatch | retry | stop | truncate =>
      cases h : a.phase <;> simp [step,bufferView,bufferOp,Model.streamBuffer,h,Model.committedCalls]

def sessionField (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol {} (fun e => .signal k (Model.SurfaceOp.stream e))) Model.streamBuffer :=
  Model.surfaceProjection k _ Model.CallSurface.stream Model.SurfaceOp.stream rfl (by intros; rfl)

theorem session_matches_component (k : Model.CardOccurrence)  (events : List (AttemptEvent)) :
    let r := streamRefinement
    let inputs := events.filterMap r.event
    r.state ((⟨{},step⟩ : Smh.Machine Attempt _).run events) = (sessionField k).state
      ((Model.sessionProtocol {} (fun e => .signal k (.stream e))).run inputs) := by
  apply Model.same_protocol_trace (streamRefinement) (sessionField k)
  simp [sessionField,Model.surfaceProjection]

theorem sessionFieldMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks ((sessionField k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

def sessionFieldExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine Model.streamBuffer :=
  Model.attemptChannel.project k

theorem streamRefinementInHost :
    Model.HostSubstitution (streamRefinement) :=
  Model.substituteInHost _

theorem sessionFieldInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionFieldExecution k)) :=
  Model.replayInHost _

theorem streamRefinementNative (k : Model.CardOccurrence) :
    Model.NativeAgreement streamRefinement (sessionFieldExecution k)
      (fun op => ((sessionFieldExecution k).event op).map attemptInput) :=
  Model.nativeBySection _ _ _ (by intro e; cases e <;> rfl)

end Unit18
