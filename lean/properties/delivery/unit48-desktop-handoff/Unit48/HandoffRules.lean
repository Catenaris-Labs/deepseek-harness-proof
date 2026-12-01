import Lean.Data.Json

/-! Independent judge for O1–O3 of `spec/delivery/unit48-desktop-handoff.md` on the macOS
hand-off observation of `evidence/delivery/unit48-desktop-handoff/desktop-handoff.e2e.ts`.
It reads the observation and does not use the semantic model.

Fixture facts: one delivery declares `delivery.<ext>` (index 0) and `other.<ext>`
(index 1); a real document application registered for `<ext>` records the path and
bytes it is asked to open. The Web asks the Host to open index 2, then 1, then 0 with
that application. Offers report each request's HTTP status and the receipt the
application wrote for it (path and content as `target` or `other`, `null` for none);
`targetReceipts` whether the target's receipt exists after each request. -/

open Lean

namespace Unit48.HandoffRules

structure Input where
  platform : String
  deriving FromJson

abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def yes : Json := toJson true

def offer (status : Nat) (file : Option String) : Json :=
  Json.arr #[toJson status, match file with | some f => Json.arr #[Json.str f, Json.str f] | none => Json.null]

/-- O2: an index outside the delivery opens nothing. O1 O3: an index inside it hands
exactly that file, with its delivered bytes, to the chosen application, once, in the
application's own process; the target is opened only by its own request. -/
def Spec (_ : Input) (o : Answer) : Prop :=
  (get o "offers" == Json.arr #[offer 404 none, offer 204 (some "other"), offer 204 (some "target")] &&
    get o "targetReceipts" == toJson [false, false, true] && get o "handlerListed" == yes &&
    get o "receiverProcess" == yes) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit48.HandoffRules
