import Unit45.Model

/-! The semantic model's prediction of the Web delivery-card download for one file size:
the frames of `browserTransfer` and the outcome `judge` accepts. Digests are reported as
whether they match the original file's. -/

open Lean

namespace Unit45

structure ObserveInput where
  mode : String
  deriving FromJson

def observe (i : ObserveInput) : Json :=
  let limit := 4 * 1024 * 1024
  let size := limit + (if i.mode == "over" then 1 else 0)
  let original := "original"
  let delivered := deliver limit size original
  let same (d : Option String) : Json := match d with | some x => toJson (x == original) | none => Json.null
  let frames := (browserTransfer ⟨limit, size, original⟩).map fun f =>
    let d := (f.getObjValAs? (Option String) "digest").toOption.join
    match f.setObjVal! "matches" (same d) with
    | .obj kvs => Json.obj (kvs.erase "digest")
    | other => other
  Json.mkObj [("frames", Json.arr frames.toArray), ("overLimit", toJson (i.mode == "over")),
    ("downloaded", same delivered), ("downloads", toJson delivered.toList.length),
    ("refused", toJson delivered.isNone), ("card", toJson true), ("recordKept", toJson true)]

end Unit45
