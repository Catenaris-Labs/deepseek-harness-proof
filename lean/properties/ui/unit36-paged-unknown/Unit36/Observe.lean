import Unit36.Model
import Unit35.Original

/-! The semantic model's prediction of the paged Web observation for one paging shape.
Checkpoints come from `Unit31.recoverySteps`; the restored cards and the cards of each
paging stage from the original Chat view (`Unit34.originalCards`,
`Unit35.Original.browserPages`) or the fork (`Unit34.scriptedCards`, `Unit35.browserPages`).
The restart facts follow the same recovery plan as unit 33: the second step's missing
result is appended as unknown and nothing is replayed. -/

open Lean Unit31 Unit34 Unit35

namespace Unit36

structure ObserveInput where
  mode : String
  deriving FromJson

def id := "u33-reused"
def firstTool := "unit36_first_probe"
def ops : List String := ["barrier", "kill", "coldRead", "adopt", "refresh", "kill", "coldRead"]

def scriptJson : Json := Json.mkObj [
  ("id", toJson id), ("firstTool", toJson firstTool), ("secondTool", toJson "unit32_probe"),
  ("firstArg", toJson "ARG_ALPHA"), ("secondArg", toJson "ARG_FRESH"), ("firstValue", toJson "RESULT_ALPHA"),
  ("secondStarted", toJson true)]

/-- The implementation the model follows: the original `2e39e70`, or the fixed fork `254a15c`. -/
inductive Variant | original | fixed

def observe (v : Variant) (i : ObserveInput) : Json := Id.run do
  let some script := (fromJson? scriptJson : Except String SplitScript).toOption | return Json.null
  let some recovery := (fromJson? (Json.mkObj [("script", scriptJson), ("ops", toJson ops)]) :
    Except String RecoveryScript).toOption | return Json.null
  let some pages := (fromJson? (Json.mkObj [("script", scriptJson), ("split", toJson (i.mode != "together")),
    ("hideStart", toJson (i.mode == "declaration-only"))]) : Except String PageScript).toOption | return Json.null
  let frames := (List.zip ops (recoverySteps recovery)).map fun (op, f) => f.setObjVal! "op" (toJson op)
  let shown := match v with | .original => originalCards script | .fixed => scriptedCards script
  let stages := match v with
    | .original => match Original.browserPages pages with
      | .ok s => toJson s
      | .error e => Json.mkObj [("error", toJson e)]
    | .fixed => toJson (browserPages pages)
  let cards := toJson (shown.map fun (c, args) => (toJson c).setObjVal! "args" (toJson args))
  let call (step : Nat) (name arg : String) := Json.mkObj [("turn", toJson (1 : Nat)), ("step", toJson step),
    ("id", toJson id), ("name", toJson name), ("arg", toJson arg)]
  let result (step : Nat) (failed : Bool) (value : String) (recorded : Bool) (source : Nat) :=
    Json.mkObj [("turn", toJson (1 : Nat)), ("step", toJson step),
      ("payload", Json.mkObj [("id", toJson id), ("failed", toJson failed), ("values", toJson [value])]),
      ("recorded", toJson recorded), ("sources", toJson [source])]
  let effect (arg : String) := toJson [toJson "first", toJson id, toJson arg]
  let effects := toJson [effect "ARG_ALPHA", effect "ARG_FRESH"]
  let first := result 1 false "RESULT_ALPHA" true 0
  let calls := toJson [call 1 firstTool "ARG_ALPHA", call 2 "unit32_probe" "ARG_FRESH"]
  return Json.mkObj [
    ("accepted", Json.mkObj [("accepted", toJson true)]), ("frames", toJson frames), ("barrierEffects", effects),
    ("crashPreserved", toJson true), ("newProcess", toJson true), ("passiveComplete", toJson true),
    ("readLeftDisk", toJson true), ("prefixKept", toJson true),
    ("repair", toJson [
      Json.mkObj [("type", toJson "tool/result"), ("sources", toJson [(1 : Nat)]), ("turn", toJson (1 : Nat)),
        ("step", toJson (2 : Nat)), ("code", toJson "TOOL_OUTCOME_UNKNOWN"), ("id", toJson id)],
      Json.mkObj [("type", toJson "step/end")],
      Json.mkObj [("type", toJson "turn/end"), ("reason", toJson "interrupted")]]),
    ("declarations", calls), ("calls", calls), ("before", toJson [first]),
    ("cold", toJson [first, result 2 true "unknown" false 1]),
    ("errorCodes", toJson ["", "TOOL_OUTCOME_UNKNOWN"]), ("terminal", toJson ["interrupted"]),
    ("cards", cards), ("refreshed", cards),
    ("adopt", Json.mkObj [("accepted", Json.mkObj [("accepted", toJson true)]), ("prefixKept", toJson true),
      ("appended", toJson ["session/end-seed"]), ("running", toJson false)]),
    ("reopened", Json.mkObj [("newProcess", toJson true), ("served", toJson true), ("disk", toJson true),
      ("active", toJson false)]),
    ("finalEffects", effects), ("requests", toJson [([] : List String), [id]]),
    ("providerErrors", toJson ([] : List String)), ("stages", stages)]

end Unit36
