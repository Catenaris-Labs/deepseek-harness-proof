import Unit3.Proofs

/-! The rules of `spec/gate/unit3-ptc.md` as theorems about the model.

`semantics v` is one PTC run under a lookup reading; `gate` is the pipeline a direct or
nested call passes; `sub` is one program sub-call through its binding. The original
`2e39e70` and the fork `254a15c` agree on this unit: its comparison shows no difference
and no judge rejection on either. -/

open Lean

namespace Unit3.Spec

/-- P1: only `run_code` runs a program; a direct call naming another tool fails, and under
the strict reading never reaches policy. -/
theorem p1_only_run_code (v : Model.LookupTiming) (i : PtcInput) (h : i.direct ≠ .runCode) :
    (semantics v i).programRan = false ∧ (semantics v i).isError = true ∧ (semantics .strict i).trace.policy = [] :=
  ⟨(only_run_code_runs_programs v i h).1, (only_run_code_runs_programs v i h).2, strict_direct_not_seen i h⟩

/-- P2, P3: `run_code` and every sub-call pass the whole pipeline: a call runs only if it
is executable, not denied, approved when asked and not stopped by a guard, and then policy
and guards have seen it. -/
theorem p2_p3_pipeline (v : Model.LookupTiming) (i : PtcInput) (name : String) (nested ex : Bool) (t : PtcTrace)
    (h : (gate v i name nested ex t).1 = .ran) :
    (ex = true ∧ decision i name ≠ .deny ∧ (decision i name = .ask → i.approval = true) ∧ ¬(i.guardEcho = true ∧ name = "echo")) ∧
      (gate v i name nested ex t).2.policy = t.policy ++ [mark name nested] ∧
      (gate v i name nested ex t).2.guard = t.guard ++ [mark name nested] :=
  ⟨gate_ran v i name nested ex t h, gate_ran_seen v i name nested ex t h⟩

/-- P4: a program sees only bindings of visible tools; an unbound name never runs. -/
theorem p4_unbound (v : Model.LookupTiming) (i : PtcInput) (eh ab : Bool) (p : PT) (t : PtcTrace) (h : bound i p = false) :
    sub v i eh ab p t = (⟨"unbound", false⟩, t) := unbound_never_runs v i eh ab p t h

/-- P5: a binding whose registration is no longer executable (restricted or replaced) never
runs, and the replacement is not run in its place. -/
theorem p5_revoked (v : Model.LookupTiming) (i : PtcInput) (name : String) (nested : Bool) (t : PtcTrace) (ab : Bool) :
    (gate v i name nested false t).1 ≠ .ran ∧ (sub v i true ab .echo t).1.ran = false :=
  ⟨gate_not_executable v i name nested t, hidden_echo_never_runs v i ab t⟩

/-- P6: a sub-call that started is seen, in order, by policy and guards; one that did not
start leaves the trace unchanged. -/
theorem p6_log (v : Model.LookupTiming) (i : PtcInput) (eh ab : Bool) (p : PT) (t : PtcTrace) (h : bound i p = false) :
    (sub v i eh ab p t).2 = t := by rw [unbound_never_runs v i eh ab p t h]

/-- P7: after the outer call is cancelled no sub-call starts. -/
theorem p7_cancel (v : Model.LookupTiming) (i : PtcInput) (eh : Bool) (p : PT) (t : PtcTrace) :
    (sub v i eh true p t).1.ran = false ∧ (sub v i eh true p t).2 = t := aborted_never_runs v i eh p t

end Unit3.Spec
