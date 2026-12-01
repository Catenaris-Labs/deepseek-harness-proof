import Unit28.Model

/-! The semantic model's prediction of the Web sibling observation for one delegation
provider and case: the stages of `laneSteps`, the notices of `predict`, and each child's
call identity and captured result as `expected` gives it. -/

open Lean

namespace Unit28

structure ObserveInput where
  provider : String
  scenario : Case
  deriving FromJson

def observe (i : ObserveInput) : Json :=
  let child (label : String) (failed : Bool) :=
    let value := "VALUE_" ++ label ++ (if failed then "_ERROR" else "_OK")
    Json.mkObj [("ownSession", toJson true), ("parentLinked", toJson true),
      ("callIds", toJson (List.replicate 5 shared)), ("values", toJson (List.replicate 3 value)),
      ("failed", toJson (List.replicate 3 failed))]
  let notices := (predict i.scenario).map fun n => Json.mkObj [("sender", toJson n.sender), ("value", toJson n.value)]
  Json.mkObj [("stages", toJson (laneSteps i.scenario)), ("notices", Json.arr notices.toArray),
    ("modelNotices", Json.arr notices.toArray),
    ("children", Json.arr #[child "ALPHA" false, child "BRAVO" (i.scenario == .mixed)]),
    ("distinctChildren", toJson true), ("tokens", toJson (2 : Nat))]

end Unit28
