import Unit42.Proofs

/-! The rules of `spec/turns/unit42-manual-retry.md` as theorems about the model.

`applyJournal` derives a Session's retry eligibility from its log, `settle` the Turn's
ending, and `requestRetry` and `submit` the admission of a retry. The original `2e39e70` and the fork `254a15c` agree on
this unit: its comparison shows no difference and no judge rejection on either.
Q42a (which request errors allow a retry) stays a question of the README. -/

open Lean

namespace Unit42.Spec

/-- M1: a Turn ending with a failed attempt after admitted input is eligible for retry. -/
theorem m1_eligible_iff (s : Facts) (seq : Nat) (phase : RetryPhase) :
    (applyJournal s seq (.endTurn phase)).ending = some seq ↔
      s.admitted = true ∧ s.failedAttempt = true ∧ manual phase = true :=
  retry_ending_iff (s := s) (seq := seq) (phase := phase)

theorem m1_timeout : manual (.failed "TIMEOUT") = true :=
  timeout_eligible 

theorem m1_failure_first (code : String) : settle (settle .active (.failed code)) .stopped = .failed code :=
  failure_first (code := code)


/-- M2: stopped or completed Turns are not eligible; a new step invalidates the old failure. -/
theorem m2_stopped : manual .stopped = false :=
  stopped_not_eligible 

theorem m2_completed : manual .completed = false :=
  completed_not_eligible 

theorem m2_stop_first (code : String) : settle (settle .active .stopped) (.failed code) = .stopped :=
  stop_first (code := code)

theorem m2_new_step (s : Facts) (seq : Nat) (phase : RetryPhase) :
    (applyJournal (applyJournal s seq .stepStart) (seq + 1) (.endTurn phase)).ending = none :=
  new_step_invalidates_old_failure (s := s) (seq := seq) (phase := phase)


/-- M3: a retry is admitted once; a recorded retry is read back without a second Turn. -/
theorem m3_once (s : Session) (a b : String) :
    requestRetry (requestRetry s a) b = requestRetry s a :=
  duplicate_retry_admits_at_most_once (s := s) (a := a) (b := b)

theorem m3_recorded (s : RetryLog) (id : Model.PromptRequestId) (phase : RetryPhase)
    (recorded : id ∈ s.receipts) :
    let later := { s with session.phase := phase }
    submit later id = (later, true) :=
  recorded_retry_is_read_only_in_any_phase (s := s) (id := id) (phase := phase) (recorded := recorded)


end Unit42.Spec
