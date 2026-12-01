import Lean.Data.Json

/-! Independent judge for X1–X4 of `spec/turns/unit43-external-stop.md` on the observation
of `evidence/turns/unit43-external-stop/external-stop.spec.ts`. It reads the schedule and
the observation and does not use the semantic model.

Fixture facts: the external process writes `before`, waits for release, writes `after` and
waits again before exiting; the tool returns `U43_RETURNED` after the process exits. -/

open Lean

namespace Unit43.Rules

structure Input where
  mode : String
  deriving FromJson

abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def arr (j : Json) : List Json := (j.getArr?.toOption.map Array.toList).getD []
def strs (xs : List String) : Json := Json.arr (xs.map Json.str).toArray
def nat (n : Nat) : Json := toJson n

def frame (aborted : Bool) (writes codes ends : List String) : Json :=
  Json.mkObj [("aborted", toJson aborted), ("writes", strs writes), ("codes", strs codes), ("ends", strs ends)]

/-- X1 X2: the signal flips at the cancel; nothing settles before the body returns;
X3 X4: the body's return settles the call and the Turn; a later cancel changes nothing. -/
def frames (mode : String) : List Json :=
  let b := ["before"]
  let ba := ["before", "after"]
  match mode with
  | "stop" => [frame false b [] [], frame true b [] [], frame true ba [] [],
      frame true ba ["ABORTED"] ["aborted"], frame true ba ["ABORTED"] ["aborted"]]
  | "stop-after-write" => [frame false b [] [], frame false ba [] [], frame true ba [] [],
      frame true ba ["ABORTED"] ["aborted"], frame true ba ["ABORTED"] ["aborted"]]
  | _ => [frame false b [] [], frame false ba [] [], frame false ba ["success"] ["completed"],
      frame false ba ["success"] ["completed"]]

def Spec (i : Input) (o : Answer) : Prop :=
  let stop := i.mode != "finish"
  (arr (get o "frames") == frames i.mode && get o "abortedMidway" == toJson stop &&
    get o "pendingEnds" == nat 0 && get o "pendingResults" == nat 0 && get o "starts" == nat 1 &&
    get o "results" == Json.arr #[Json.mkObj [("linked", toJson true), ("callId", Json.str "u43-one"),
      ("isError", toJson stop), ("returned", toJson (!stop)), ("code", Json.str (if stop then "ABORTED" else "success"))]] &&
    get o "ends" == strs [if stop then "aborted" else "completed"] && get o "external" == strs ["before", "after"] &&
    get o "requests" == nat (if stop then 1 else 2)) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit43.Rules
