import Unit43.Proofs

/-! The rules of `spec/turns/unit43-external-stop.md` as theorems about the model.

`step` advances a run through cancellation, external writes and the body's exit; `result`
is the call's recorded result. The original `2e39e70` and the fork `254a15c` agree on
this unit: its comparison shows no difference and no judge rejection on either. -/

open Lean

namespace Unit43.Spec

/-- X1, X2: a cancelled call waits for its body, and the body's external write lands. -/
theorem x2_waits : result .waiting true = .pending :=
  cancellation_waits 

theorem x2_external_write (s : Run) (x : String) (waiting : s.body = .waiting) :
    let next := [.cancel, .externalWrite x, .exit].foldl step s
    next.effects = s.effects ++ [x] ∧ result next.body next.cancelled = .aborted :=
  cancellation_does_not_undo_external_write (s := s) (x := x) (waiting := waiting)

theorem x2_effects (xs : List α) (b : Body) (c : Bool) : (settle xs b c).1 = xs :=
  committed_effects_survive (xs := xs) (b := b) (c := c)


/-- X3: a body finishing after cancellation is aborted; later events change nothing. -/
theorem x3_aborted : result .done true = .aborted :=
  finished_after_cancel 

theorem x3_late_events (s : Run) (events : List ExternalEvent) (done : s.body = .done) :
    events.foldl step s = s :=
  drained_run_ignores_late_events (s := s) (events := events) (done := done)


/-- X4: without cancellation the call succeeds. -/
theorem x4_success : result .done false = .success :=
  finished_normally 


end Unit43.Spec
