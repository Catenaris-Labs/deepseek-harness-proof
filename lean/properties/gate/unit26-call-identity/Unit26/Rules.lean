import Lean.Data.Json

/-! Independent judge for I1 and I2 of `spec/gate/unit26-call-identity.md`. It does not
use the semantic model. A guard denies the call unless `allow`. -/

open Lean

namespace Unit26.Rules

structure Input where
  id : String
  label : String
  allow : Bool
  deriving FromJson

structure Identity where
  callId : String
  rootCallId : String
  agent : Nat
  session : String
  toolSet : Nat
  token : Nat
  parent : Option String
  name : String
  deriving FromJson, BEq

structure Visit where
  stage : String
  identity : Identity
  deriving FromJson

structure Answer where
  value : List Visit
  deriving FromJson

def Spec (i : Input) (o : Answer) : Prop :=
  let expected : Identity := ⟨i.id, i.id, 1, i.label, 1, 1, none, "probe"⟩
  (o.value.map (·.stage) == (if i.allow then ["policy", "guard", "wrapper", "body", "result"]
                              else ["policy", "guard", "result"]) &&
    o.value.all (·.identity == expected)) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit26.Rules
