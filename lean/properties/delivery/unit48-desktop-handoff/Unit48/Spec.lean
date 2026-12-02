import Unit48.Proofs

/-! The rules of `spec/delivery/unit48-desktop-handoff.md` as theorems about the model.

`dispatch` selects a delivery record by its slot, `offers` hands it to the local opener
and `receive` is the opener's receipt. The original `2e39e70` and the fork `254a15c` agree on
this unit: its comparison shows no difference and no judge rejection on either. -/

open Lean

namespace Unit48.Spec

/-- O1, O3: the slot's own file is handed over, once, with the delivered path and content. -/
theorem o1_recorded (p : α) : dispatch [p] 0 = some p :=
  recorded (p := p)

theorem o1_offered (files : List (String × String)) (slot : Nat)
    (file : String × String) (found : dispatch files slot = some file) :
    offers ⟨files, [slot]⟩ = [(204, some file)] :=
  offered_file_comes_from_its_slot (files := files) (slot := slot) (file := file) (found := found)

theorem o3_receipt_address (a b : Model.FileRef) : receiptAddress a = receiptAddress b ↔ a = b :=
  receipt_address_injective (a := a) (b := b)

theorem o3_wrong_receipt [DecidableEq α] (sent other : α) (different : sent ≠ other) :
    receive (.accepted sent) other = .accepted sent :=
  wrong_receipt_preserves_pending (sent := sent) (other := other) (different := different)


/-- O2: a slot outside the record opens nothing. -/
theorem o2_missing (p : α) : dispatch [p] 1 = none :=
  missing (p := p)

theorem o2_no_receipt [DecidableEq α] (xs : List α) (i : Nat)
    (absent : dispatch xs i = none) (target : α) : receive (openSlot xs i) target = .missing :=
  missing_slot_cannot_produce_receipt (xs := xs) (i := i) (absent := absent) (target := target)


end Unit48.Spec
