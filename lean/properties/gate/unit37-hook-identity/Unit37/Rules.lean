import Lean.Data.Json

/-! Independent judge for H1 and H2 of `spec/gate/unit37-hook-identity.md`. It does not
use the semantic model. The pre-execute policy denies the call unless `granted`. -/

open Lean

namespace Unit37.Rules

structure Input where
  id : String
  session : String
  granted : Bool
  deriving FromJson

structure Answer where
  value : List (String × (String × String))
  deriving FromJson

def Spec (i : Input) (o : Answer) : Prop :=
  let stages := if i.granted then ["policy", "guard", "wrapper", "body", "post", "result"]
                else ["policy", "post", "result"]
  o.value = stages.map (·, (i.session, i.id))

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit37.Rules
