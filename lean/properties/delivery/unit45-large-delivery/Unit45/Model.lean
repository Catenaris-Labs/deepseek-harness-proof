import Model
import Lean.Data.Json

/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Unit45

def deliver (limit size : Nat) (content : α) : Option α := if size ≤ limit then some content else none

/-- Both the decoder and the UI use the same measured byte count. -/
def downloadBytes (limit : Nat) (payload : List UInt8) := deliver limit payload.length payload

structure LargeDeliveryTrace where
  limit : Nat
  size : Nat
  original : String
  downloaded : Option String
  downloads : Nat
  refused : Bool
  card : Bool
  deriving FromJson

def judge (mode : String) (t : LargeDeliveryTrace) : Option String := Id.run do
  if !["exact","over"].contains mode || t.limit != 4*1024*1024 || t.original.length != 64 then return some "fixture"
  if t.size != t.limit + (if mode == "over" then 1 else 0) then return some "size"
  if t.downloaded != deliver t.limit t.size t.original then return some "content"
  if t.downloads != (if t.downloaded.isSome then 1 else 0) || t.refused != t.downloaded.isNone then return some "browser outcome"
  if !t.card then return some "delivery record"
  return none

structure DownloadSize where
  limit : Nat
  size : Nat
  digest : String
  deriving FromJson

def browserTransfer (i : DownloadSize) : List Json :=
  let bytes := deliver i.limit i.size i.digest
  let frame := fun (value : Option String) (failed : Bool) => Json.mkObj [
    ("downloads", toJson value.toList.length), ("digest", toJson value),
    ("failed", toJson failed), ("card", toJson true)]
  [frame none false, frame none false, frame none false, frame bytes bytes.isNone]

def nativeInput (k : Model.CardOccurrence) : Model.SessionOp → Option (List UInt8)
  | .signal j (.downloadChunk bs) => if k = j then some (bs) else none
  | _ => none

end Unit45
