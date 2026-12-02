import Unit18.Proofs

/-! The rules of `spec/turns/unit18-model-stream-retry.md` as theorems about the model.

`Attempt` is one model attempt in a step; `step` applies a stream event, a retry, a stop,
a truncation or the batch run. The original `2e39e70` and the fork `254a15c` agree on this
unit: its comparison shows no difference and no judge rejection on either. -/

open Lean

namespace Unit18.Spec

/-- M1: nothing is dispatched while the attempt streams; a failed attempt dispatches
nothing, and only complete proposals are committed. -/
theorem m1_settle_first (a : Attempt) (h : a.phase = .streaming) (canRetry : Bool) (id : ProposedCallId)
    (absent : (id, true) ∉ a.pending) :
    step a .runBatch = a ∧ (step a (.streamError canRetry)).pending = [] ∧
      (step (step a (.streamError canRetry)) .runBatch).executed = a.executed ∧ id ∉ (step a .finish).committed :=
  ⟨streaming_cannot_dispatch a h, (failed_attempt_does_not_dispatch a h canRetry).1,
    (failed_attempt_does_not_dispatch a h canRetry).2, only_complete_proposals_are_committed a h id absent⟩

/-- M2: a retry keeps the user message and the executed tools, discards the failed buffer,
and a committed batch runs once. -/
theorem m2_retry (a : Attempt) (events : List AttemptEvent) :
    (step a .retry).userMessages = a.userMessages ∧ (step a .retry).executed = a.executed ∧
      (events.foldl step a).userMessages = a.userMessages ∧ step (step a .runBatch) .runBatch = step a .runBatch :=
  ⟨(retry_preserves_user_and_executed_tools a).1, (retry_preserves_user_and_executed_tools a).2,
    user_admitted_once_through_any_attempt_events a events, a_committed_batch_runs_at_most_once a⟩

theorem m2_discard (a : Attempt) (h : a.phase = .streaming) :
    (step (step (step (step a (.streamError true)) .retry) .finish) .runBatch).executed = a.executed :=
  retry_discards_failed_buffer a h

/-- M3: a stop while backing off cancels the retry, and an ended attempt ignores late
events. -/
theorem m3_end (a : Attempt) (events : List AttemptEvent) :
    (a.phase = .backingOff → step (step a .stop) .retry = step a .stop) ∧
      (a.phase = .stopped ∨ a.phase = .failed ∨ a.phase = .truncated → events.foldl step a = a) :=
  ⟨stop_during_backoff_cancels_retry a, terminal_attempts_ignore_late_events a events⟩

/-- M4: at the output limit even complete calls are not run. -/
theorem m4_truncated (a : Attempt) (h : a.phase = .streaming) : (step (step a .truncate) .runBatch).executed = a.executed :=
  truncation_blocks_even_complete_calls a h

end Unit18.Spec
