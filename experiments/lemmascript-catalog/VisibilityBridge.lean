import «VisibilityProgram.types»
import Unit2

namespace DshVisibility
open Unit2

private def admits (r : Rst) (n : Nm) :=
  !Pure.rejectsName r.allow.isSome ((r.allow.getD []).contains n) true (r.deny.contains n)

private theorem admits_eq (r : Rst) (n : Nm) : admits r n = r.admits n := by
  cases h : r.allow with
  | none => simp [admits, Rst.admits, Pure.rejectsName, h]
  | some xs =>
    simp [admits, Rst.admits, Pure.rejectsName, h]

private def layer (s : St) (sc : Sc) (n : Nm) :=
  (s.rsts.filter (·.sc == sc)).all (fun r => admits r n)

private def select (global ancestor own : Option Reg) (allowed : Bool) :=
  let slot := Pure.visibleSlot global.isSome ancestor.isSome own.isSome allowed
  if slot = "own" then own else if slot = "ancestor" then ancestor else if slot = "global" then global else none

private theorem select_eq (g a o : Option Reg) (b : Bool) :
    select g a o b = o.or (guardOpt b (a.or g)) := by
  cases o <;> cases a <;> cases g <;> cases b <;> rfl

def view (s : St) (sc : Sc) (n : Nm) : Option Reg :=
  match sc with
  | .G => lookup s .G n
  | .A => select (lookup s .G n) none (lookup s .A n) (layer s .A n)
  | .B => select (lookup s .G n) (lookup s .A n) (lookup s .B n) (layer s .A n && layer s .B n)

theorem view_eq (s : St) (sc : Sc) (n : Nm) : view s sc n = visible .chain s sc n := by
  cases sc <;> simp [view, select_eq, layer, admits_eq, visible, allAdmit]

theorem own_first (s sc n r) (h : lookup s sc n = some r) : view s sc n = some r := by
  rw [view_eq]; exact own_wins .chain s sc n r h

theorem narrow (s : St) (r : Rst) (sc n reg)
    (ok : view {s with rsts := s.rsts ++ [r]} sc n = some reg) : view s sc n = some reg := by
  rw [view_eq] at ok ⊢; exact restrict_narrows .chain s r sc n reg ok

theorem order (s : St) (a b : Rst) (sc n) :
    view {s with rsts := s.rsts ++ [a,b]} sc n = view {s with rsts := s.rsts ++ [b,a]} sc n := by
  simpa only [view_eq] using restrict_order .chain s a b sc n

def snapshot (s : St) (admitted : List (Nm × Reg)) (n : Nm) (otherScope : Bool) := do
  let admittedReg ← admitted.lookup n
  let current ← view s .B n
  if Pure.snapshotMatch s.closed otherScope (decide (current.defId = admittedReg.defId))
      (decide (current = admittedReg)) then some admittedReg else none

theorem snapshot_sound (s : St) (admitted : List (Nm × Reg)) (n r other)
    (ok : snapshot s admitted n other = some r) : view s .B n = some r := by
  rw [view_eq]
  apply snap_sound .chain s admitted n r
  unfold snapshot at ok
  cases ha : admitted.lookup n with
  | none => simp [ha] at ok
  | some a =>
    cases hv : view s .B n with
    | none => simp [ha, hv] at ok
    | some v =>
      by_cases eq : v = a
      · subst v
        simp [ha, hv, Pure.snapshotMatch] at ok
        simp_all [snapView, ← view_eq]
      · simp [ha, hv, Pure.snapshotMatch, eq] at ok

end DshVisibility

namespace DshVisibility
open Unit2

/-- The source implements one policy. Universal equality with every
    hypothetical lookup policy in the old model is inconsistent. -/
theorem no_single_view_for_all_variants :
    ¬ ∃ impl : St → Sc → Nm → Option Reg, ∀ v s sc n, impl s sc n = visible v s sc n := by
  rintro ⟨impl, agree⟩
  let inherited : Reg := ⟨.A, .x, 0, 0⟩
  let s : St := {regs := [inherited]}
  have chain := agree .chain s .B .x
  have flat := agree .flat s .B .x
  change impl s .B .x = some inherited at chain
  change impl s .B .x = none at flat
  rw [chain] at flat
  contradiction

end DshVisibility
