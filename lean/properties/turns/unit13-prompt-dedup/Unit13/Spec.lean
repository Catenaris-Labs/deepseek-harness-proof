import Unit13.Proofs

/-! The rules of `spec/turns/unit13-prompt-dedup.md` as theorems about the model.

`SubmissionEntry` is one request ID's admission state; `admit`, `step` and `update` its
transitions. The original `2e39e70` and the fork `254a15c` agree on this unit: its
comparison shows no difference and no judge rejection on either. -/

open Lean

namespace Unit13.Spec

/-- D1: admitting a request twice is the same as once; however deliveries interleave, it
is inserted, claimed and run at most once. -/
theorem d1_once (s : SubmissionEntry) (ops : List SubmissionAction) :
    admit (admit s true).1 true = admit s true ∧
      ((ops.foldl step ({} : SubmissionEntry)).insertions ≤ 1 ∧ (ops.foldl step ({} : SubmissionEntry)).claims ≤ 1 ∧
        (ops.foldl step ({} : SubmissionEntry)).executions ≤ 1) :=
  ⟨valid_admission_is_idempotent s, repeated_delivery_never_inserts_or_executes_twice ops⟩

/-- D2: a retry after the claim, the run or the removal is answered as accepted and changes
nothing. -/
theorem d2_retry (s : SubmissionEntry) (h : s.phase = .claimed ∨ s.phase = .executed ∨ s.phase = .removed) (valid : Bool) :
    admit s valid = (s, .accepted) := retry_after_claim_or_execution_is_read_only s h valid

/-- D3: one request ID's actions do not change another's. -/
theorem d3_identity (entries : RequestKey → SubmissionEntry) (key other : RequestKey) (op : SubmissionAction) (different : other ≠ key) :
    update entries key op other = entries other := one_request_does_not_change_another entries key other op different

/-- D4: an invalid submission of an unseen request is rejected and enqueues nothing. -/
theorem d4_invalid (s : SubmissionEntry) (h : s.phase = .unseen) : admit s false = (s, .rejected) :=
  absent_invalid_request_has_no_effect s h

end Unit13.Spec
