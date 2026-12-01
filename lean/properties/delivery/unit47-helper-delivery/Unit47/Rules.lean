import Lean.Data.Json

/-! Independent judge for H1 and H2 of `spec/delivery/unit47-helper-delivery.md`. The
Host and the helper hold different files under one logical name. It does not use the
semantic model. -/

open Lean

namespace Unit47.Rules

structure Input where
  localHash : String
  sourceHash : String
  online : Bool
  deriving FromJson

structure Answer where
  value : Option String
  deriving FromJson

/-- H1: an online helper serves its own file. H2: a lost transport fails the read. -/
def Spec (i : Input) (o : Answer) : Prop :=
  o.value = (if i.online then some i.sourceHash else none)

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit47.Rules
