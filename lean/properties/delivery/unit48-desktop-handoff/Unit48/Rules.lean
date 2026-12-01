import Lean.Data.Json

/-! Independent judge for O1 and O2 of `spec/delivery/unit48-desktop-handoff.md` on the
`present.open` route. `files` lists the delivered files as `[name, digest]`; each
request opens one index. It does not use the semantic model. -/

open Lean

namespace Unit48.Rules

structure Input where
  files : List (String × String)
  slots : List Nat
  deriving FromJson

structure Answer where
  value : List (Nat × Option (String × String))
  deriving FromJson

/-- O1: an index within the delivery hands over exactly that file, once, and succeeds.
O2: an index outside it fails and hands over nothing. -/
def Spec (i : Input) (o : Answer) : Prop :=
  (o.value.length == i.slots.length &&
    (i.slots.zip o.value).all fun (index, (status, handoff)) =>
      match i.files[index]? with
      | some file => 200 ≤ status && status < 300 && handoff == some file
      | none => status ≥ 400 && handoff.isNone) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit48.Rules
