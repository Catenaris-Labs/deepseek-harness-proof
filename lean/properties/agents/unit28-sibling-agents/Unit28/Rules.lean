import Lean.Data.Json

/-! Independent judge for C2 and C3 of `spec/agents/unit28-sibling-agents.md` on the
settlement-notice component. It reads the settled children and the parent notices
observed after each settlement and does not use the semantic model. -/

open Lean

namespace Unit28.Rules

structure Settled where
  sender : String
  callId : String
  text : String
  failed : Bool
  deriving FromJson

structure Input where
  ops : List Settled
  deriving FromJson

structure Notice where
  sender : String
  value : String
  deriving FromJson, BEq

structure Answer where
  value : List (List Notice)
  deriving FromJson

/-- After the k-th settlement the parent holds one notice per settlement so far, in
order, each naming its child and carrying that child's final reply. -/
def Spec (i : Input) (o : Answer) : Prop :=
  (o.value.length == i.ops.length &&
    (List.range i.ops.length).all fun k =>
      o.value[k]? == some ((i.ops.take (k + 1)).map fun s => ⟨s.sender, s.text⟩)) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit28.Rules
