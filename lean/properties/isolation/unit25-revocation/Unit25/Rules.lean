import Lean.Data.Json

/-! Independent judge for V1 of `spec/isolation/unit25-revocation.md` on the session
media route. `file.version` is the version of `file.bytes`. It does not use the
semantic model. -/

open Lean

namespace Unit25.Rules

structure File where
  version : String
  bytes : String
  deriving FromJson

structure Input where
  requested : String
  file : File
  deriving FromJson

structure Answer where
  value : List String × (String × String)
  deriving FromJson

/-- V1: a matching version is served directly; any other version redirects to the
current one; the served bytes belong to the final URL's version. -/
def Spec (i : Input) (o : Answer) : Prop :=
  o.value = ((if i.requested == i.file.version then [] else [i.file.version]), (i.file.version, i.file.bytes))

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

/-! ### V2: job subscriptions follow the share -/

structure VisibilityInput where
  ops : List Bool
  deriving FromJson

structure VisibilityAnswer where
  value : List (Bool × Bool)
  deriving FromJson

/-- The owner may always follow jobs; a viewer only while the share is not withdrawn. -/
def VisibilitySpec (i : VisibilityInput) (o : VisibilityAnswer) : Prop :=
  o.value = i.ops.map fun withdrawn => (true, !withdrawn)

instance (i : VisibilityInput) (o : VisibilityAnswer) : Decidable (VisibilitySpec i o) := by
  unfold VisibilitySpec; infer_instance

end Unit25.Rules
