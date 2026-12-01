import Lean.Data.Json

/-! Independent judge for R1–R5 of `spec/recovery/unit20-result-stream-recovery.md` on the
Web observation of `evidence/recovery/unit20-result-stream-recovery/result-stream-recovery.e2e.ts`.
It reads the scenario and the observation and does not use the semantic model.

Fixture facts: session B runs first and ends with `U20_B_USER`, result `U20_B_RESULT_1`
and reply `U20_B_FINAL` (effect `b1`). Session A's prompt `U20_A_USER` runs tool 1
(`U20_A_RESULT_1`, effect `a1`), then in the `reply` lane streams `U20_A_HEAD`,
`U20_A_MIDDLE`, `U20_A_TAIL`, or in the `tool` lane runs tool 2 (`U20_A_RESULT_2`, effect
`a2`) before that reply. The target (the `MIDDLE` increment, or tool 2's result) is held
from the browser; then the follow reconnects, the page reloads, or the browser shows B
while A continues. The reply ends complete, fails with `AUTH` after `MIDDLE`, or is
stopped after `MIDDLE`. Stages count the target on screen and in A's durable history:
before the cut, after it, and after recovery (or before and while B is shown). Each
session view reports its durable and shown markers and tool calls, whether the follow
wire carried exactly the durable records, and whether the records are contiguous. -/

open Lean

namespace Unit20.WebRules

structure Input where
  lane : String
  transition : String
  ending : String
  deriving FromJson

abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def arr (j : Json) : List Json := (j.getArr?.toOption.map Array.toList).getD []
def strs (xs : List String) : Json := Json.arr (xs.map Json.str).toArray
def nat (n : Nat) : Json := toJson n
def yes : Json := toJson true
def pair (a b : Nat) : Json := toJson [a, b]

def bMarkers := ["U20_B_USER", "U20_B_RESULT_1", "U20_B_FINAL"]

/-- R1: a view shows its durable records, delivered once each and contiguously, and no
transient row is left. -/
def recovered (v : Json) : Bool :=
  get v "shownMarkers" == get v "diskMarkers" && get v "shownTools" == get v "diskTools" &&
    get v "wireMatchesDisk" == yes && get v "contiguous" == yes && get v "transientRows" == nat 0

/-- R2 R3: the missed target is absent until the recovery and then shown once; a held tool
result is already durable. While B is shown, A's target never appears. -/
def stagesOk (i : Input) (o : Json) : Bool :=
  let stored := if i.lane == "tool" then 1 else 0
  get o "stages" == if i.transition == "switchSession" then toJson [pair 0 0, pair 0 0]
    else toJson [pair 0 0, pair 0 stored, pair 1 stored]

/-- R2 R5: A's conversation, ending as the scenario ends. A failed reply leaves only its
audit; a stopped one keeps the delivered prefix; a completed one keeps all of it. -/
def conversation (i : Input) : List String :=
  let results := if i.lane == "tool" then ["U20_A_RESULT_1", "U20_A_RESULT_2"] else ["U20_A_RESULT_1"]
  let reply := match i.ending with
    | "complete" => ["U20_A_HEAD", "U20_A_MIDDLE", "U20_A_TAIL"]
    | "cancel" => ["U20_A_HEAD", "U20_A_MIDDLE"]
    | _ => []
  ("U20_A_USER" :: results) ++ reply

def ending (i : Input) : String :=
  match i.ending with | "complete" => "completed" | "fail" => "error:AUTH" | _ => "aborted:user"

def a (i : Input) (o : Json) : Bool :=
  let v := get o "a"
  recovered v && get v "diskMarkers" == strs (conversation i) &&
    get v "diskTools" == strs (if i.lane == "tool" then ["u20-a-tool1", "u20-a-tool2"] else ["u20-a-tool1"]) &&
    get v "endReason" == Json.str (ending i) && get o "terminalView" == yes

/-- R3: every call ran once, the restored result included; nothing was re-run. -/
def effects (i : Input) (o : Json) : Bool :=
  get o "effects" == strs (if i.lane == "tool" then ["b1", "a1", "a2"] else ["b1", "a1"]) &&
    get o "attempts" == Json.mkObj [("a", nat 2), ("b", nat 2)]

/-- R4: B shows only B's conversation, before, during and after A's activity. -/
def b (i : Input) (o : Json) : Bool :=
  let v := get o "b"
  recovered v && get v "diskMarkers" == strs bMarkers && get v "diskTools" == strs ["u20-b-tool1"] &&
    get v "endReason" == Json.str "completed" && get o "stayedInOtherSession" == yes &&
    (arr (get o "otherViews")).length == (if i.transition == "switchSession" then 3 else 1) &&
    (arr (get o "otherViews")).all (· == strs bMarkers)

/-- The scenario's transition and cut happened as stated. -/
def exercised (i : Input) (o : Json) : Bool :=
  get o "targetHeld" == yes && get o "recoveryAtRightBoundary" == yes &&
    get o "navigations" == nat (if i.transition == "reload" then 1 else 0)

def Spec (i : Input) (o : Answer) : Prop :=
  (exercised i o && stagesOk i o && a i o && b i o && effects i o) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit20.WebRules
