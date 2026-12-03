import Unit45.Proofs
import Unit45.Observe

/-! The rules of `spec/delivery/unit45-large-delivery.md` as theorems about the model.

`deliver` and `downloadBytes` read a whole file under `maxFileBytes`. The original `2e39e70` and the fork `254a15c` agree on
this unit: its comparison shows no difference and no judge rejection on either. -/

open Lean

namespace Unit45.Spec

/-- L1: a file within the limit reads back byte for byte. -/
theorem l1_at_limit (limit : Nat) (content : α) : deliver limit limit content = some content :=
  at_limit (limit := limit) (content := content)

theorem l1_exact (limit : Nat) (src received : List UInt8) :
    downloadBytes limit src = some received ↔ src.length ≤ limit ∧ src = received :=
  successful_download_has_exact_bytes (limit := limit) (src := src) (received := received)

theorem l1_accepted (limit size : Nat) (content observed : α)
    (h : deliver limit size content = some observed) : content = observed :=
  accepted_content (limit := limit) (size := size) (content := content) (observed := observed) (h := h)

theorem l1_chunked (chunks : List (List UInt8)) (limit : Nat) :
    (downloadBytes limit chunks.flatten).isSome =
      decide (Model.byteCursor.run (chunks.map List.length) ≤ limit) :=
  chunked_download_admission (chunks := chunks) (limit := limit)


/-- L2: a file over the limit is refused, not truncated. -/
theorem l2_refused (limit size : Nat) (content : α) (h : limit < size) :
    deliver limit size content = none :=
  above_limit (limit := limit) (size := size) (content := content) (h := h)

theorem l2_stays_refused (limit : Nat) (bytes extra : List UInt8)
    (large : limit < bytes.length) : downloadBytes limit (bytes ++ extra) = none :=
  extending_oversized_file_stays_refused (limit := limit) (bytes := bytes) (extra := extra) (large := large)


/-- L3: an oversized download settles as a save failure: no frame ever has a download, the
last one reports the failure, and the delivery card stays. The Web observation also keeps
the delivery record (`observe`). -/
theorem l3_failure (limit size : Nat) (digest : String) (h : limit < size) :
    let pending := Json.mkObj [("downloads", toJson (0 : Nat)), ("digest", toJson (none : Option String)),
      ("failed", toJson false), ("card", toJson true)]
    browserTransfer ⟨limit, size, digest⟩ = [pending, pending, pending,
      Json.mkObj [("downloads", toJson (0 : Nat)), ("digest", toJson (none : Option String)),
        ("failed", toJson true), ("card", toJson true)]] := by
  simp [browserTransfer, deliver, Nat.not_le.mpr h]

theorem l3_record_kept (mode : String) :
    (observe ⟨mode⟩).getObjValD "card" = toJson true ∧ (observe ⟨mode⟩).getObjValD "recordKept" = toJson true := by
  constructor <;> rfl

end Unit45.Spec
