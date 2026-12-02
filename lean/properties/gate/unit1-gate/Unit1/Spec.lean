import Unit1.Proofs

/-! The rules of `spec/gate/unit1-gate.md` as theorems about the model.

`semantics v` is the pipeline's outcome for one call, under the late (`v := .late`, the
code) or strict (Q1) lookup reading. The original `2e39e70` and the fork `254a15c` agree on
this unit: its 256-case comparison shows no difference and no judge rejection on either. -/

open Lean

namespace Unit1.Spec

/-- R1: a policy that calls `next()` allows. -/
theorem r1_default (i : GateInput) (h : i.pre = .next) : (decision i).1 = .allow := by
  simp [decision, h]

/-- R2, R3: a denial or a cancellation is final; nothing runs. -/
theorem r2_r3_final (v : Model.LookupTiming) (i : GateInput) :
    (i.pre = .deny → (semantics v i).runs = false) ∧ (i.pre = .cancel → (semantics v i).runs = false) :=
  ⟨deny_is_final v i, cancel_is_final v i⟩

/-- R4: an asked call runs only with an `allowed-once` answer from an Agent's approval
service; without a channel it is denied. -/
theorem r4_ask (v : Model.LookupTiming) (i : GateInput) (hask : i.pre = .ask) :
    ((semantics v i).runs = true → i.approval = some (.decided .allowed) ∧ i.hasAgent = true) ∧
      (i.approval = none → (semantics v i).runs = false) :=
  ⟨ask_needs_grant v i hask, no_channel_denies v i hask⟩

/-- R5: guards run only after an allow; any denial is final; guards only narrow, in any
order, and no more guards run than are registered. -/
theorem r5_guards (v : Model.LookupTiming) (i : GateInput) (gs gs' : List Bool) (perm : gs.Perm gs') :
    (true ∈ i.guards → (semantics v i).runs = false) ∧
      (semantics v { i with guards := gs }).runs = (semantics v { i with guards := gs' }).runs ∧
      (semantics v i).guardsCalled ≤ i.guards.length :=
  ⟨guard_denial_is_final v i, guard_order_irrelevant v i gs gs' perm, guards_called_le v i⟩

theorem r5_narrow (v : Model.LookupTiming) (i : GateInput) (g : Bool)
    (h : (semantics v { i with guards := g :: i.guards }).runs = true) : (semantics v i).runs = true :=
  guards_only_narrow v i g h

/-- R6: the body runs exactly when the call passed policy, approval and guards, the tool
exists, the wrapper called `next()`, and no cancellation came first. -/
theorem r6_runs (v : Model.LookupTiming) (i : GateInput) :
    (semantics v i).runs = true ↔ i.abort ≠ .entry ∧ i.tool = .echo ∧ (decision i).1 = .allow ∧
      i.guards.any id = false ∧ i.wrapper = .next ∧ i.abort ≠ .pre ∧ i.abort ≠ .wrapper :=
  runs_iff v i

/-- R7: an unknown tool never runs; under the strict reading it is not even asked. -/
theorem r7_unknown (v : Model.LookupTiming) (i : GateInput) (h : i.tool = .ghost) :
    (semantics v i).runs = false ∧ (semantics .strict i).asked = false :=
  ⟨unknown_never_runs v i h, strict_unknown_not_asked i h⟩

/-- R8: a cancellation at entry skips everything with `ABORTED_BEFORE_DISPATCH`; a body
that ran ends ok or `ABORTED`. -/
theorem r8_cancel (v : Model.LookupTiming) (i : GateInput) :
    (i.abort = .entry → semantics v i = ⟨false, false, 0, some .abortedBeforeDispatch⟩) ∧
      ((semantics v i).runs = true → (semantics v i).err = none ∨ (semantics v i).err = some .aborted) :=
  ⟨entry_abort_skips_everything v i, ran_then_ok_or_aborted v i⟩

end Unit1.Spec
