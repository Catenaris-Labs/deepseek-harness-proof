import Unit38.Model
import Unit38.Proofs

/-! The rules of `spec/recovery/unit38-job-host-crash.md` as theorems about the model.

The model follows the original `2e39e70` (`Variant.original`); the fork `254a15c` is
`Variant.fixed`, which differs only in `adopt`. Each theorem cites its rule. A rule the
original does not meet is stated as `¬` with a counterexample state, the one the Web suite
reproduces on the real code (`job-crash.e2e.ts`, mode `running`), where `smh check` and the
rule judge `Unit38.Rules.j3` see the same failure. -/

namespace Unit38.Spec

open Unit38

/-- A job the fixture starts and, unless `terminal` is given, leaves running at the crash. -/
def fixture (terminal : Option String) : JobRecoveryState :=
  beforeCrash ⟨"job"⟩ ⟨"session"⟩ terminal false

/-- J1: stopping the Turn that started a job does not end it: the job stays live,
unsettled and keeps its output. -/
theorem j1_stop_keeps_job (s : JobRecoveryState) : step s .stopTurn = s := rfl

theorem j1_running_after_stop : (step (fixture none) .stopTurn).live = true ∧
    (step (fixture none) .stopTurn).history.settlement = none := ⟨rfl, rfl⟩

/-- J2: a crash keeps the durable record: identity, settlement, read output and notice. -/
theorem j2_record_survives_crash (s : JobRecoveryState) : (step s .crash).history = s.history := rfl

theorem j2_producer_settlement_survives (s : JobRecoveryState) (v : String) (h : s.history.settlement = some v) :
    (step s .crash).history.settlement = some v := h

/-- J3 as a claim about a writable resume: a job with only a registration at the crash is
settled `interrupted` when the Session is adopted, and a later crash and adoption add
nothing. -/
def J3 (v : Variant) : Prop :=
  ∀ s : JobRecoveryState, s.history.settlement = none →
    (adopt v (step s .crash)).history.settlement = some "interrupted" ∧
    adopt v (step (adopt v (step s .crash)) .crash) = step (adopt v (step s .crash)) .crash

/-- J3 fails on the original (issue 9): its resume leaves the running job unsettled. -/
theorem j3_original_fails : ¬ J3 .original := by
  intro h
  have := (h (fixture none) rfl).1
  simp [adopt, step, restart, fixture] at this
  cases this

/-- The counterexample, as the suite reproduces it: the job running at the crash has no
settlement after the Session is adopted. -/
theorem j3_original_counterexample : (adopt .original (step (fixture none) .crash)).history.settlement = none := rfl

theorem j3_fixed : J3 .fixed := by
  intro s h
  refine ⟨by simp [adopt, step, restart, h], ?_⟩
  simp [adopt, step, restart, h]

/-- J3 does not touch a job the producer or a kill settled before the crash. -/
theorem j3_settled_unchanged (v : Variant) (s : JobRecoveryState) (status : String)
    (h : s.history.settlement = some status) : (adopt v (step s .crash)).history = s.history := by
  cases v <;> simp [adopt, step, restart, h]

/-- J4: a new Host has no live job and no buffered output, and the producer is not rerun. -/
theorem j4_no_live_job (v : Variant) (s : JobRecoveryState) :
    (adopt v (step s .crash)).live = false ∧ (adopt v (step s .crash)).ring = [] ∧
      (adopt v (step s .crash)).runs = s.runs := by
  cases v <;> by_cases h : s.history.settlement.isNone <;> simp [adopt, step, restart, h]

theorem j4_follow_missing (v : Variant) (id : Model.JobId) (s : JobRecoveryState) :
    retained id (adopt v (step s .crash)) = none := by
  cases v <;> by_cases h : s.history.settlement.isNone <;>
    simp [adopt, step, restart, retained, Model.acceptedValue, h]

end Unit38.Spec
