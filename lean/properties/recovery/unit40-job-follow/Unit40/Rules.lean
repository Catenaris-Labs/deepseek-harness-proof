import Lean.Data.Json

/-! Independent judge for J1–J3 of `spec/recovery/unit40-job-follow.md` on the
production output ring. Chunks are appended in order; the observer reads from a byte
cursor at a chunk boundary. It does not use the semantic model. -/

open Lean

namespace Unit40.Rules

structure Input where
  cap : Nat
  chunks : List String
  cursor : Nat
  deriving FromJson

structure Answer where
  earliest : Nat
  next : Nat
  lossy : Bool
  texts : List String
  deriving FromJson

def bytes (s : String) : Nat := s.utf8ByteSize

def Spec (i : Input) (o : Answer) : Prop :=
  let total := (i.chunks.map bytes).foldl (· + ·) 0
  let all := String.join i.chunks
  let read := String.join o.texts
  -- The bytes from the cursor to the end of the stream.
  let fromCursor := ((all.toUTF8.toList.drop i.cursor).toArray)
  (-- J1: what is retained fits the capacity.
   total - o.earliest ≤ i.cap && o.earliest ≤ total &&
   -- J2: a read ends at the end of the stream.
   o.next == total &&
   -- J3: missing output is reported exactly when the cursor precedes the retained bytes;
   -- otherwise the read is everything from the cursor.
   o.lossy == decide (i.cursor < o.earliest) &&
   (o.lossy || read.toUTF8.toList == fromCursor.toList) &&
   (!o.lossy || bytes read ≤ total - o.earliest)) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit40.Rules
