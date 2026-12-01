import Lean.Data.Json

/-! Independent judge for the recovery table of `spec/recovery/unit21-host-crash-recovery.md`
on the Web crash observation of `evidence/recovery/unit21-host-crash-recovery/host-crash-recovery.e2e.ts`.
It reads the crash cut and the observation and does not use the semantic model.

Fixture facts: each case kills the Host at one cut. `queued`: prompt `U21_QUEUED` is
accepted and queued behind a running turn (`U21_LEAD`). `claimed`: prompt `U21_CLAIMED`
is claimed by a turn that has not yet written its `user/message` or started a step. The
tool cuts follow prompt `U21_TOOL`, whose model calls `u21-prior`, `u21-target`,
`u21-tail` (each Bash appends its name to an effect file): `beforeEffect` after
`u21-target`'s `tool/call` and before its Bash runs, `afterEffect` after its Bash wrote
and before its result, `afterResult` after all three results and before `turn/end`. The
Host is restarted, read passively, the original prompt is retried with its request ID,
killed and restarted again, retried again, then woken with `U21_WAKE` (and retried once
more if an input was restored). Frames report, after each operation, whether the
original prompt is queued, how many `user/message`s it has, the effects, and every
call's result (`TOOL_NOT_STARTED`, `TOOL_OUTCOME_UNKNOWN` or the effect name). -/

open Lean

namespace Unit21.WebRules

structure Input where
  scenario : String
  deriving FromJson

abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def arr (j : Json) : List Json := (j.getArr?.toOption.map Array.toList).getD []
def strs (xs : List String) : Json := Json.arr (xs.map Json.str).toArray
def yes : Json := toJson true
def nat (n : Nat) : Json := toJson n
def row (id value : String) : Json := Json.arr #[Json.str id, Json.str value]

def inputCase (i : Input) : Bool := i.scenario == "queued" || i.scenario == "claimed"

/-- The input that was accepted but has no `user/message` at the cut. -/
def pending (i : Input) : List String :=
  match i.scenario with | "queued" => ["U21_QUEUED"] | "claimed" => ["U21_CLAIMED"] | _ => []

def users (i : Input) : List String :=
  match i.scenario with | "queued" => ["U21_LEAD"] | "claimed" => [] | _ => ["U21_TOOL"]

def effects (i : Input) : List String :=
  match i.scenario with
  | "beforeEffect" => ["prior"] | "afterEffect" => ["prior", "target"]
  | "afterResult" => ["prior", "target", "tail"] | _ => []

/-- A durable result is kept; a recorded call without a result is `TOOL_OUTCOME_UNKNOWN`
whether or not its Bash ran; a requested call without `tool/call` is `TOOL_NOT_STARTED`. -/
def results (i : Input) : Json :=
  match i.scenario with
  | "beforeEffect" | "afterEffect" => Json.arr #[row "u21-prior" "prior", row "u21-target" "TOOL_OUTCOME_UNKNOWN",
      row "u21-tail" "TOOL_NOT_STARTED"]
  | "afterResult" => Json.arr #[row "u21-prior" "prior", row "u21-target" "target", row "u21-tail" "tail"]
  | _ => Json.arr #[]

/-- Queued and claimed inputs without a `user/message` stay pending with their identity
and are admitted once; an admitted input is not admitted again. -/
def inputs (i : Input) (o : Json) : Bool :=
  let later := users i ++ pending i ++ ["U21_WAKE"]
  get o "recoveredQueue" == strs (pending i) && get o "beforeUsers" == strs (users i) &&
    get o "lastUsers" == strs later && get o "nextModelUsers" == strs later &&
    get o "sameRequestAccepted" == yes &&
    (arr (get o "frames")).all (fun f => match (get f "admissions").getNat?.toOption with
      | some n => n ≤ 1 | none => false) &&
    (match (arr (get o "frames")).getLast? with
     | some f => get f "admissions" == nat 1 && get f "queued" == toJson false
     | none => false)

/-- Tool outcomes are classified, kept and passed to the model; nothing is re-run. -/
def tools (i : Input) (o : Json) : Bool :=
  get o "recoveredResults" == results i && get o "nextModelResults" == results i &&
    get o "beforeEffects" == strs (effects i) && get o "recoveredEffects" == strs (effects i) &&
    get o "afterWakeEffects" == strs (effects i) && get o "restartModelRequests" == nat 0 &&
    (arr (get o "frames")).all (fun f => get f "effects" == strs (effects i))

/-- The open turn ends `interrupted`; the log keeps its prefix, a passive read changes
nothing, and recovering the same log again appends nothing. -/
def turn (o : Json) : Bool :=
  get o "repairEnds" == strs ["interrupted"] && get o "passiveReadPreservedDisk" == yes &&
    get o "prefixUnchanged" == yes && get o "repairIdempotent" == yes && get o "crashes" == nat 2

def Spec (i : Input) (o : Answer) : Prop := (inputs i o && tools i o && turn o) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit21.WebRules
