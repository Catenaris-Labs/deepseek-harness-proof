import Model.AwaitWindow

namespace Model.AwaitWindow

/-- Without cancellation, every request completed inside the claim window
    commutes with the claim and settles as if it arrived after the target's
    `user/message`. -/
theorem window_without_stop_linearizes :
    ∀ ops ∈ windowSchedules, PausedRequest.stop ∉ ops →
      observe (runWindow false .window ops) = observe (runWindow false .after ops) := by
  decide +kernel

/-- Issue 10: a cancellation inside the claim window drops the claimed target.
    It is neither queued nor admitted, and a retry with its request ID is
    acknowledged without requeueing it. -/
theorem stop_in_window_loses_target :
    let o := observe (runWindow false .window [.stop])
    o.users = [] ∧ o.nextTurn = [] ∧ o.nextStep = [] ∧ o.ends = ["aborted"] ∧ o.requeued = false := by
  decide +kernel

/-- Every window schedule that contains a cancellation has no atomic order. -/
theorem stop_in_window_not_linearizable :
    ∀ ops ∈ windowSchedules, (PausedRequest.stop ∈ ops ↔ ¬ linearizable false ops) := by
  decide +kernel

/-- The candidate repair returns claimed input to the front of its lane on
    cancellation. Every schedule then settles like an atomic order. -/
theorem restoring_cancel_linearizes : ∀ ops ∈ windowSchedules, linearizable true ops := by
  decide +kernel

/-- Under the repair, cancellation inside the window equals cancellation before the claim. -/
theorem restoring_cancel_is_cancel_before_claim :
    ∀ ops ∈ windowSchedules, PausedRequest.stop ∈ ops →
      observe (runWindow true .window ops) = observe (runWindow true .before ops) := by
  decide +kernel

/-- A duplicate request completed while admission is suspended leaves one admitted target. -/
theorem admission_retry_admits_once :
    (observe (runAdmission [.retry])).users = ["AWAIT_TARGET"] ∧
    (observe (runAdmission [.submit, .retry])).users = ["AWAIT_OTHER", "AWAIT_TARGET"] := by
  decide +kernel

end Model.AwaitWindow
