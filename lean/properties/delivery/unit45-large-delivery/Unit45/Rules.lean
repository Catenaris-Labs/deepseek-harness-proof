import Lean.Data.Json

/-! Independent judge for L1 and L2 of `spec/delivery/unit45-large-delivery.md` on the
production complete-file read. It does not use the semantic model. -/

open Lean

namespace Unit45.Rules

structure Input where
  cap : Nat
  bytes : List Nat
  deriving FromJson

structure Answer where
  value : Option (List Nat)
  deriving FromJson

/-- L1: a file within the cap reads back byte for byte. L2: a larger one is refused. -/
def Spec (i : Input) (o : Answer) : Prop :=
  o.value = (if i.bytes.length ≤ i.cap then some i.bytes else none)

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit45.Rules
