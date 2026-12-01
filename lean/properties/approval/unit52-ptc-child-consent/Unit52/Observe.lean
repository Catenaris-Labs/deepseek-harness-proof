import Unit52.Model

/-! The semantic model's prediction of the Web PTC consent observation for one pair of
answers: approval-journal frames from `journalSteps`, visible approval controls from
`visibleControls`, and the asks, decisions, child dispatch and file effect `predict` and
`judge` give. -/

open Lean

namespace Unit52

structure ObserveInput where
  mode : String
  deriving FromJson

def observe (i : ObserveInput) : Json :=
  let answers := (i.mode != "deny-root", i.mode == "allow-child")
  let p := predict answers
  let child := step .parentPending (.parentReply answers.1) == .childPending
  Json.mkObj [("frames", toJson (journalSteps answers)),
    ("controls", toJson ((visibleControls answers).map fun (a, b) => [a, b])),
    ("presentBeforeAnswer", p.getObjValD "before"), ("asks", p.getObjValD "asks"),
    ("decisions", toJson (if child then ["allowed-once", if answers.2 then "allowed-once" else "rejected"] else ["rejected"])),
    ("decisionsMatchAsks", toJson true), ("uniqueAsks", toJson true),
    ("children", toJson (if child then [["write", "u52-root:ptc:1", "u52-root", "u52-root"]] else ([] : List (List String)))),
    ("content", p.getObjValD "content")]

end Unit52
