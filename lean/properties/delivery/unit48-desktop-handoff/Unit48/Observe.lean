import Unit48.Model

/-! The semantic model's prediction of the macOS hand-off observation: the offers `offers`
makes for the fixture's three requests and the receipts `receiverChecks` expects at the
delivered target. Paths and contents are reported as `target` or `other`. -/

open Lean

namespace Unit48

structure ObserveInput where
  platform : String
  deriving FromJson

def observe (_ : ObserveInput) : Json :=
  let request : OpenRequest := ⟨[("target", "target"), ("other", "other")], [2, 1, 0]⟩
  let offer (o : Nat × Option (String × String)) : Json :=
    Json.arr #[toJson o.1, match o.2 with | some f => Json.arr #[toJson f.1, toJson f.2] | none => Json.null]
  Json.mkObj [("offers", Json.arr ((offers request).map offer).toArray),
    ("targetReceipts", toJson (receiverChecks request)), ("handlerListed", toJson true),
    ("receiverProcess", toJson true)]

end Unit48
