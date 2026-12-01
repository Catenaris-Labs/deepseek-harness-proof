import Lean.Data.Json

/-! Independent judge for D1 and D2 of `spec/delivery/unit22-file-delivery.md`. It does
not use the semantic model. Each source is `[[owner, path], content]`. -/

open Lean

namespace Unit22.Rules

structure Input where
  owner : String
  path : String
  sources : List ((String × String) × String)
  deriving FromJson

structure Answer where
  value : Option String
  deriving FromJson

/-- D1 D2: a read resolves the path in the owner's own workspace and returns its current
content, or reports a missing file. -/
def Spec (i : Input) (o : Answer) : Prop :=
  o.value = (i.sources.find? (·.1 == (i.owner, i.path))).map (·.2)

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit22.Rules
