import Unit1.Model

namespace Unit1.LookupSpec

/-- The production probe samples the approval answerer and the registered body independently. -/
structure LookupAnswer where
  asked : Bool
  runs : Bool
  deriving Lean.FromJson

/-- R7 / Q1. Under the early reading an unknown name cannot prompt the user. -/
def early (i : GateInput) (o : LookupAnswer) : Prop :=
  i.tool = .ghost → o.asked = false ∧ o.runs = false

/-- R4a–b, R7, R8a/e, Q1. Under the dispatch-time reading an ask for an unknown
name still reaches the answerer when a service and agent exist and the request
has not been cancelled before delivery. Neither reading permits the body to run. -/
def late (i : GateInput) (o : LookupAnswer) : Prop :=
  i.tool = .ghost → o.runs = false ∧
    (o.asked = true ↔ i.pre = .ask ∧ i.hasAgent = true ∧ i.approval.isSome = true ∧
                      i.abort ≠ .entry ∧ i.abort ≠ .pre)

instance (i : GateInput) (o : LookupAnswer) : Decidable (early i o) := by
  unfold early
  infer_instance

instance (i : GateInput) (o : LookupAnswer) : Decidable (late i o) := by
  unfold late
  infer_instance

end Unit1.LookupSpec
