import Lean.Data.Json

/-! Independent judge for L1–L3 of `spec/delivery/unit45-large-delivery.md` on the Web
download observation of `evidence/delivery/unit45-large-delivery/large-delivery.e2e.ts`.
It reads the size case and the observation and does not use the semantic model.

Fixture facts: `maxFileBytes` is 4 MiB; a delivered file of exactly 4 MiB (`exact`) or
one byte more (`over`) is downloaded from its delivery card in Chrome. Frames sample,
before and during the download and after it settles, the number of downloads, whether
the downloaded bytes match the original (`null` when nothing was downloaded), whether the
save failure is shown, and whether the card is visible. -/

open Lean

namespace Unit45.CardRules

structure Input where
  mode : String
  deriving FromJson

abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def arr (j : Json) : List Json := (j.getArr?.toOption.map Array.toList).getD []
def yes : Json := toJson true
def no : Json := toJson false

def frame (downloads : Nat) (same failed : Json) : Json :=
  Json.mkObj [("downloads", toJson downloads), ("matches", same), ("failed", failed), ("card", yes)]

/-- L1: a file within the limit downloads whole, once. L2: a larger one is refused, not
truncated: nothing is downloaded. L3: a refusal is reported as a save failure and the
delivery card and its record stay. Nothing is downloaded or reported before it settles. -/
def Spec (i : Input) (o : Answer) : Prop :=
  (let over := i.mode == "over"
   let pending := frame 0 Json.null no
   let settled := if over then frame 0 Json.null yes else frame 1 yes no
   match (arr (get o "frames")).reverse with
   | last :: earlier => last == settled && earlier.all (· == pending) && !earlier.isEmpty
   | [] => false) &&
  get o "overLimit" == toJson (i.mode == "over") &&
  get o "downloaded" == (if i.mode == "over" then Json.null else yes) &&
  get o "downloads" == toJson (if i.mode == "over" then 0 else (1 : Nat)) &&
  get o "refused" == toJson (i.mode == "over") && get o "card" == yes && get o "recordKept" == yes

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit45.CardRules
