import Lean.Data.Json

/-! Independent judge for I1 of `spec/agents/unit31-same-turn-calls.md` on the V4
lifecycle reader. One step declares `ids` and settles results in `order`. It does not
use the semantic model. -/

open Lean

namespace Unit31.Rules

structure Input where
  ids : List String
  order : List String
  deriving FromJson

structure Answer where
  value : Bool
  deriving FromJson

/-- I1: readable exactly when each declared ID occurs once and every declared call has
exactly one result. -/
def Spec (i : Input) (o : Answer) : Prop :=
  o.value = (i.ids.eraseDups.length == i.ids.length && i.order.length == i.ids.length &&
             i.ids.all fun id => i.order.count id == 1)

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit31.Rules
