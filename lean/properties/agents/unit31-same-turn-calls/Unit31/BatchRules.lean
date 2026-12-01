import Lean.Data.Json

/-! Independent judge for I1–I3 of `spec/agents/unit31-same-turn-calls.md` on the Web batch
observation of `evidence/agents/unit31-same-turn-calls/same-turn-calls.e2e.ts`. It reads
the layout and the observation and does not use the semantic model.

Fixture facts: the model asks for two `unit31_probe` calls, `ARG_ALPHA` returning
`RESULT_ALPHA` and `ARG_BETA` failing with `RESULT_BETA`. `forward` and `reverse` put both
in one batch (`reverse` releases BETA first); `steps` asks for them in two steps of one
turn. With `reuse`, BETA's call ID is ALPHA's (`unit31-first`), else `unit31-second`. A
rejected batch reports its frames, the audited attempt, what was advertised, dispatched
and settled, the turn's error code, whether the log reads back, and the tool cards shown
live and after a reload. Otherwise the observation reports each call's turn and step
(relative to the first call), ID, name and argument; each result's turn, step, the index
of the call it cites and its payload; whether starts and results are in journal order;
the results the model received; the cards shown live and after a reload; whether the log
reads back; and the order of advertisements and settlements. -/

open Lean

namespace Unit31.BatchRules

structure Input where
  layout : String
  reuse : Bool
  deriving FromJson

abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def arr (j : Json) : List Json := (j.getArr?.toOption.map Array.toList).getD []
def strs (xs : List String) : Json := Json.arr (xs.map Json.str).toArray
def nat (n : Nat) : Json := toJson n
def yes : Json := toJson true

def payload (id : String) (failed : Bool) (value : String) : Json :=
  Json.mkObj [("id", Json.str id), ("failed", toJson failed), ("values", strs [value])]

/-- I2: a batch that repeats a call ID is rejected before dispatch: the attempt is
audited, nothing is advertised, prepared, run or settled, the turn ends with
`INVALID_RESPONSE`, the log reads back, and no tool card appears. -/
def rejected (o : Json) : Bool :=
  get o "rejected" == yes && get o "attempts" == Json.arr #[strs ["unit31-first", "unit31-first"]] &&
    get o "advertised" == strs [] && get o "dispatched" == strs [] && get o "results" == strs [] &&
    get o "terminal" == Json.str "INVALID_RESPONSE" && get o "readable" == yes && get o "cards" == toJson [0, (0 : Nat)] &&
    (arr (get o "frames")).all fun f => get f "prepares" == strs [] && get f "bodies" == strs [] &&
      get f "advertised" == strs [] && get f "results" == strs []

/-- I1 I3: each call is dispatched in its own step, its result cites it and carries its
own outcome, the model receives both, the log reads back, and the Web shows one card per
call with its own result, before and after a reload. -/
def accepted (i : Input) (o : Json) : Bool :=
  let split := i.layout == "steps"
  let idB := if i.reuse then "unit31-first" else "unit31-second"
  let call (step : Nat) (id arg : String) := Json.mkObj [("turn", nat 0), ("step", nat step), ("id", Json.str id),
    ("name", Json.str "unit31_probe"), ("arg", Json.str arg)]
  let p := payload "unit31-first" false "RESULT_ALPHA"
  let q := payload idB true "RESULT_BETA"
  let result (step source : Nat) (pl : Json) := Json.mkObj [("turn", nat 0), ("step", nat step),
    ("source", nat source), ("payload", pl)]
  let stepB := if split then 1 else 0
  let card (id state value : String) (turn : Json) := Json.mkObj [("turn", turn), ("id", Json.str id),
    ("name", Json.str "unit31_probe"), ("state", Json.str state), ("values", strs [value])]
  let cardsOk (cs : Json) := match arr cs with
    | [x, y] => get x "turn" == get y "turn" &&
        x == card "unit31-first" "ok" "RESULT_ALPHA" (get x "turn") && y == card idB "error" "RESULT_BETA" (get x "turn")
    | _ => false
  let action (adv : Bool) (id : String) := Json.mkObj [("advertise", toJson adv), ("id", Json.str id)]
  get o "rejected" == toJson false &&
    get o "calls" == Json.arr #[call 0 "unit31-first" "ARG_ALPHA", call stepB idB "ARG_BETA"] &&
    get o "audit" == Json.arr #[result 0 0 p, result stepB 1 q] && get o "ordered" == yes &&
    get o "model" == Json.arr #[p, q] && get o "readable" == yes &&
    cardsOk (get o "shown") && get o "reloaded" == get o "shown" &&
    get o "actions" == (if split then Json.arr #[action true "unit31-first", action false "unit31-first", action true idB, action false idB]
      else Json.arr #[action true "unit31-first", action true idB, action false "unit31-first", action false idB])

def Spec (i : Input) (o : Answer) : Prop :=
  (if i.reuse && i.layout != "steps" then rejected o else accepted i o) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit31.BatchRules
