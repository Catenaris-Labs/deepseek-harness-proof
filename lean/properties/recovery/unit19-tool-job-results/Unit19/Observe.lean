import Unit19.Model

/-! The semantic model's prediction of the Web parallel-read observation for one mode:
three reads start together, finish in reverse, and `predict` decides how many results
are committed after each release; the batch commits in model (native) or submission
(PTC) order under each call's identity. -/

open Lean

namespace Unit19

structure ObserveInput where
  mode : String
  deriving FromJson

def observe (i : ObserveInput) : Json :=
  let ids : List Model.ToolCallId := [⟨"a"⟩, ⟨"b"⟩, ⟨"c"⟩]
  let rows := predict ids.reverse
  let final := rows.getLastD []
  let ptc := i.mode == "ptc"
  Json.mkObj [
    ("starts", toJson ids), ("physicalCompletion", toJson ids.reverse),
    ("committedAfter", toJson ((rows.take 2).map List.length)), ("beforeHead", toJson ([] : List String)),
    ("commits", toJson final), ("received", toJson final),
    ("ids", toJson (if ptc then ["1", "2", "3"] else ["a", "b", "c"])),
    ("parents", toJson (if ptc then [true, true, true] else ([] : List Bool)))]

end Unit19
