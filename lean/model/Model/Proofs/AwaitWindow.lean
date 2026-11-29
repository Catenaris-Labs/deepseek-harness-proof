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

private theorem apply_keeps_aborted (l : LiveAgent) (op : PausedRequest) (h : op ≠ .stop) :
    (apply l op).aborted = l.aborted := by
  cases op <;> simp_all [apply, submitLive, move] <;> split <;> simp_all <;> (try split) <;> simp_all

private theorem foldl_keeps_aborted (ops : List PausedRequest) (l : LiveAgent) (h : PausedRequest.stop ∉ ops) :
    (ops.foldl apply l).aborted = l.aborted := by
  induction ops generalizing l with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun m => h (List.mem_cons_of_mem _ m))]
    exact apply_keeps_aborted l op (fun e => h (e ▸ List.mem_cons_self))

/-- Regression frame for the cancellation fix: for every request sequence without a
    stop, at every position, the restoring and the original Host settle identically. -/
theorem restore_frame (pos : Pos) (ops : List PausedRequest) (h : PausedRequest.stop ∉ ops) :
    runWindow true pos ops = runWindow false pos ops := by
  have key : ∀ l : LiveAgent, l.aborted = false → (ops.foldl apply l).aborted = false :=
    fun l hl => (foldl_keeps_aborted ops l h).trans hl
  cases pos <;> simp [runWindow, key]

/-- The frame is tight on the recorded window: every schedule with a stop is changed by the fix. -/
theorem restore_changes_every_window_stop : ∀ ops ∈ windowSchedules, PausedRequest.stop ∈ ops →
    observe (runWindow true .window ops) ≠ observe (runWindow false .window ops) := by
  decide +kernel

/-- A duplicate request completed while admission is suspended leaves one admitted target. -/
theorem admission_retry_admits_once :
    (observe (runAdmission [.retry])).users = ["AWAIT_TARGET"] ∧
    (observe (runAdmission [.submit, .retry])).users = ["AWAIT_OTHER", "AWAIT_TARGET"] := by
  decide +kernel

end Model.AwaitWindow
