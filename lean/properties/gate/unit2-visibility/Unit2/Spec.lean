import Unit2.Proofs

/-! The rules of `spec/gate/unit2-visibility.md` as theorems about the model.

`step v` is one registry operation and `visible v` the registration a scope sees, under the
code's inheritance (`v := .chain`) or the readings of Q4 and Q5. The original `2e39e70`
and the fork `254a15c` agree on this unit: its comparison shows no difference and no
judge rejection on either. -/

open Lean

namespace Unit2.Spec

/-- V1: a second registration of a name in one layer fails as a duplicate. -/
theorem v1_duplicate (v : Variant) (s : St) (i : Nat) (sc : Sc) (n : Nm) (taken : (lookup s sc n).isSome = true) :
    (step v s i (.reg sc n)).2 = some "duplicate" := by
  simp [step, lookup] at taken ⊢; simp [taken]

/-- V2: a scope's own registration shadows its ancestors' and the global one. -/
theorem v2_shadow (v : Variant) (s : St) (sc : Sc) (n : Nm) (r : Reg) (h : lookup s sc n = some r) :
    visible v s sc n = some r := own_wins v s sc n r h

/-- V3: without its own registration, B inherits A's, else the global one, when the
restrictions on its chain admit the name. -/
theorem v3_inherit (s : St) (n : Nm) (own : lookup s .B n = none) (a : allAdmit s .A n = true) (b : allAdmit s .B n = true) :
    visible .chain s .B n = (lookup s .A n).or (lookup s .G n) := by
  simp [visible, own, a, b, guardOpt]

/-- V4: a restriction in the global layer, or naming nothing, fails. -/
theorem v4_invalid (v : Variant) (s : St) (i : Nat) (allow : Option AllowV) (deny : Option Nm) (sc : Sc) :
    (step v s i (.restrict .G allow deny)).2 = some "global" ∧
      (sc ≠ .G → (step v s i (.restrict sc none none)).2 = some "empty") := by
  refine ⟨by simp [step], fun h => ?_⟩
  cases sc <;> simp_all [step]

/-- V5: restrictions only narrow, and their order does not matter. -/
theorem v5_restrict (v : Variant) (s : St) (r r₁ r₂ : Rst) (sc : Sc) (n : Nm) (reg : Reg)
    (h : visible v { s with rsts := s.rsts ++ [r] } sc n = some reg) :
    visible v s sc n = some reg ∧
      visible v { s with rsts := s.rsts ++ [r₁, r₂] } sc n = visible v { s with rsts := s.rsts ++ [r₂, r₁] } sc n :=
  ⟨restrict_narrows v s r sc n reg h, restrict_order v s r₁ r₂ sc n⟩

/-- V6: undoing a step removes exactly that registration and that restriction. -/
theorem v6_undo (v : Variant) (s : St) (i k : Nat) :
    (step v s i (.undo k)).1.regs = s.regs.filter (·.id != k) ∧ (step v s i (.undo k)).1.rsts = s.rsts.filter (·.id != k) :=
  ⟨rfl, rfl⟩

/-- V7: the global view sees only global registrations. -/
theorem v7_global (v : Variant) (s : St) (n : Nm) : visible v s .G n = lookup s .G n := global_view v s n

/-- V8: a scope's definitions are exactly the registrations its lookup and execution see. -/
theorem v8_same_set (v : Variant) (s : St) (sc : Sc) (r : Reg) :
    r ∈ allNames.filterMap (visible v s sc) ↔ ∃ m, visible v s sc m = some r := by
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨m, _, h⟩; exact ⟨m, h⟩
  · rintro ⟨m, h⟩; exact ⟨m, by cases m <;> simp [allNames], h⟩

/-- V9: the snapshot's view holds only admitted names that are still the same visible
registration. -/
theorem v9_snapshot (v : Variant) (s : St) (adm : List (Nm × Reg)) (n : Nm) (r : Reg) (h : snapView v s adm n = some r) :
    visible v s .B n = some r ∧ adm.lookup n = some r :=
  ⟨snap_sound v s adm n r h, snap_admitted v s adm n r h⟩

end Unit2.Spec
