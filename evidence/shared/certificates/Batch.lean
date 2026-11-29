import Unit31
namespace BatchCertificate
open Unit31
inductive Key | a | b | c
inductive Word | empty | one (x : Key) | two (x y : Key) | three (x y z : Key)
def Key.id : Key → Model.ToolCallId
  | .a => ⟨"a"⟩ | .b => ⟨"b"⟩ | .c => ⟨"c"⟩
def Word.keys : Word → List Key
  | .empty => [] | .one x => [x] | .two x y => [x,y] | .three x y z => [x,y,z]
theorem words_cover (xs : List Key) (bound : xs.length ≤ 3) : ∃ w : Word, w.keys = xs := by
  cases xs with
  | nil => exact ⟨.empty,rfl⟩
  | cons x xs => cases xs with
    | nil => exact ⟨.one x,rfl⟩
    | cons y xs => cases xs with
      | nil => exact ⟨.two x y,rfl⟩
      | cons z xs => cases xs with
        | nil => exact ⟨.three x y z,rfl⟩
        | cons _ _ => simp at bound

def reader (ids order : Word) : Bool :=
  replayable [] ((ids.keys.map (advertiseId ∘ Key.id)) ++ (order.keys.map (settleId ∘ Key.id)))

abbrev WriterFrame := List String × List String × List String × Bool × String
def writer (patched : Bool) (w : Word) : WriterFrame :=
  let ids := w.keys.map Key.id
  let original : BatchAdmission := ⟨ids,ids.map advertiseId⟩
  let plan := if patched then admit [] ids else original
  let out := plan.dispatch.map (·.raw)
  (out,plan.history.map (fun e => e.id.raw),out,
    replayable [] (plan.history ++ plan.dispatch.map settleId),
    if patched && !decide ids.Nodup then "INVALID_RESPONSE" else "completed")

/-- Batches the duplicate-ID fix is meant to change: a call ID occurs twice. -/
def trigger (w : Word) : Bool := !decide (w.keys.map Key.id).Nodup

/-- Regression frame: the two writers agree exactly on batches without a duplicate call ID. -/
theorem frame : ∀ w : Word, (writer true w = writer false w ↔ trigger w = false) := by
  intro w
  cases w with
  | empty => decide
  | one x => cases x <;> decide
  | two x y => cases x <;> cases y <;> decide
  | three x y z => cases x <;> cases y <;> cases z <;> decide
end BatchCertificate
