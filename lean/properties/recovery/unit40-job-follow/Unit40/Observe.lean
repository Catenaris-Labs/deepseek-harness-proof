import Unit40.Model

/-! The semantic model's prediction of the Web follow observation for one ring size: the
four timelines of `followStages`, the reconnect anchor from `reconnectRing`, the end
`judge` accepts, and the resumed follower's frames: each fixture chunk fills one frame
(6 bytes, the fixture's frame limit), the first marked lossy when its cursor was evicted. -/

open Lean

namespace Unit40

structure ObserveInput where
  mode : String
  deriving FromJson

def observe (i : ObserveInput) : Json :=
  let cap := if i.mode == "evicted" then 12 else 64
  let (base, kept) := reconnectRing cap
  let endAt := base + (kept.map String.utf8ByteSize).sum
  let cursor := "头\n".utf8ByteSize
  let delivered := readChunks cursor base kept ++ ["Z"]
  let (_, frames) := delivered.foldl (fun (acc : Nat × List Json) text =>
    let (pos, out) := acc
    let next := pos + text.utf8ByteSize
    (next, out ++ [Json.mkObj [("next", toJson next), ("lossy", toJson (out.isEmpty && lost cursor base)),
      ("chunks", Json.arr #[Json.mkObj [("atByte", toJson pos), ("value", toJson text)]])]])) (start cursor base, [])
  Json.mkObj [("frames", Json.arr frames.toArray), ("timelines", toJson (followStages cap)), ("cursor", toJson "头\n".utf8ByteSize),
    ("earliest", toJson base), ("terminal", toJson (endAt + "Z".utf8ByteSize)), ("eofFrames", toJson (0 : Nat))]

end Unit40
