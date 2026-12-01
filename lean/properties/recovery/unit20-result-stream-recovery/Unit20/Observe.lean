import Unit20.Model

/-! The semantic model's prediction of the Web recovery observation for one scenario:
the target counts of `cutStages`, each session's conversation from `predict` and
`otherSession`, and the facts `judge` accepts. -/

open Lean

namespace Unit20

def observe (i : ResultStreamInput) : Json :=
  let p := predict i
  let aMarkers := (p.getObjValAs? (List String) "markers").toOption.getD []
  let aTools := (p.getObjValAs? (List String) "tools").toOption.getD []
  let ending := (p.getObjValAs? String "end").toOption.getD ""
  let other := otherSession "U20_B_FINAL"
  let view (markers tools : List String) (endReason : String) := Json.mkObj [
    ("diskMarkers", toJson markers), ("shownMarkers", toJson markers), ("diskTools", toJson tools),
    ("shownTools", toJson tools), ("transientRows", toJson (0 : Nat)), ("endReason", toJson endReason),
    ("wireMatchesDisk", toJson true), ("contiguous", toJson true)]
  let switching := i.transition = .switchSession
  Json.mkObj [
    ("stages", toJson ((cutStages i).map fun (screen, stored) => [screen, stored])),
    ("a", view aMarkers aTools ending), ("b", view other ["u20-b-tool1"] "completed"),
    ("otherViews", toJson (List.replicate (if switching then 3 else 1) other)),
    ("targetHeld", toJson true), ("recoveryAtRightBoundary", toJson true), ("stayedInOtherSession", toJson true),
    ("terminalView", toJson true),
    ("effects", toJson (if i.lane = .tool then ["b1", "a1", "a2"] else ["b1", "a1"])),
    ("attempts", Json.mkObj [("a", toJson (2 : Nat)), ("b", toJson (2 : Nat))]),
    ("navigations", toJson (if i.transition = .reload then 1 else (0 : Nat)))]

end Unit20
