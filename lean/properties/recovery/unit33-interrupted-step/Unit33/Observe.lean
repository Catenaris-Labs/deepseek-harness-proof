import Unit33.Model

/-! The semantic model's prediction of the Web step-crash observation. Checkpoints come
from `Unit31.recoverySteps`; cards from `originalCards` (the original, `observe`) or
`scriptedCards` (the fork, `observeFixed`). The remaining fields follow
the same recovery plan: the second call's missing result is appended as unknown, its step
and Turn are closed, adoption appends only the seed marker, and nothing is replayed.
Hosts are named `first`, `second` and `third`; a result's source is the index of the
recorded call it answers. -/

open Lean Unit31

namespace Unit33

structure ObserveInput where
  boundary : String
  deriving FromJson

def ops : List String := ["barrier", "kill", "coldRead", "adopt", "refresh", "kill", "coldRead"]

def scriptJson (id : String) (started : Bool) : Json := Json.mkObj [
  ("id", toJson id), ("firstTool", toJson "unit32_probe"), ("secondTool", toJson "unit32_probe"),
  ("firstArg", toJson "ARG_ALPHA"), ("secondArg", toJson "ARG_FRESH"), ("firstValue", toJson "RESULT_ALPHA"),
  ("secondStarted", toJson started)]

/-- `cardsOf` is the unit's card projection of the scripted log. -/
def observeFor (number : Nat) (cardsOf : SplitScript → List (Card × List String)) (i : ObserveInput) : Json := Id.run do
  let id := s!"u{number}-reused"
  let started := i.boundary == "returned-RESULT_FRESH"
  let some script := (fromJson? (scriptJson id started) : Except String SplitScript).toOption | return Json.null
  let some recovery := (fromJson? (Json.mkObj [("script", scriptJson id started), ("ops", toJson ops)]) :
    Except String RecoveryScript).toOption | return Json.null
  let frames := (List.zip ops (recoverySteps recovery)).map fun (op, f) => f.setObjVal! "op" (toJson op)
  let cards := toJson ((cardsOf script).map fun (c, args) => (toJson c).setObjVal! "args" (toJson args))
  let call (step : Nat) (arg : String) := Json.mkObj [("turn", toJson (1 : Nat)), ("step", toJson step),
    ("id", toJson id), ("name", toJson "unit32_probe"), ("arg", toJson arg)]
  -- A call that never started has no `tool/call` for its repaired result to cite.
  let result (step : Nat) (failed : Bool) (value : String) (recorded : Bool) (sources : List Nat) :=
    Json.mkObj [("turn", toJson (1 : Nat)), ("step", toJson step),
      ("payload", Json.mkObj [("id", toJson id), ("failed", toJson failed), ("values", toJson [value])]),
      ("recorded", toJson recorded), ("sources", toJson sources)]
  let repairSources : List Nat := if started then [1] else []
  let effect (arg : String) := toJson [toJson "first", toJson id, toJson arg]
  let effects := toJson ((["ARG_ALPHA"] ++ (if started then ["ARG_FRESH"] else [])).map effect)
  let first := result 1 false "RESULT_ALPHA" true [0]
  return Json.mkObj [
    ("accepted", Json.mkObj [("accepted", toJson true)]), ("frames", toJson frames), ("barrierEffects", effects),
    ("crashPreserved", toJson true), ("newProcess", toJson true), ("passiveComplete", toJson true),
    ("readLeftDisk", toJson true), ("prefixKept", toJson true),
    ("repair", toJson [
      Json.mkObj [("type", toJson "tool/result"), ("sources", toJson repairSources), ("turn", toJson (1 : Nat)),
        ("step", toJson (2 : Nat)), ("code", toJson (if started then "TOOL_OUTCOME_UNKNOWN" else "TOOL_NOT_STARTED")),
        ("id", toJson id)],
      Json.mkObj [("type", toJson "step/end")],
      Json.mkObj [("type", toJson "turn/end"), ("reason", toJson "interrupted")]]),
    ("declarations", toJson [call 1 "ARG_ALPHA", call 2 "ARG_FRESH"]),
    ("calls", toJson ([call 1 "ARG_ALPHA"] ++ (if started then [call 2 "ARG_FRESH"] else []))),
    ("before", toJson [first]),
    ("cold", toJson [first, result 2 true (if started then "unknown" else "notStarted") false repairSources]),
    ("errorCodes", toJson ["", if started then "TOOL_OUTCOME_UNKNOWN" else "TOOL_NOT_STARTED"]),
    ("terminal", toJson ["interrupted"]), ("cards", cards), ("refreshed", cards),
    ("adopt", Json.mkObj [("accepted", Json.mkObj [("accepted", toJson true)]), ("prefixKept", toJson true),
      ("appended", toJson ["session/end-seed"]), ("running", toJson false)]),
    ("reopened", Json.mkObj [("newProcess", toJson true), ("served", toJson true), ("disk", toJson true),
      ("active", toJson false)]),
    ("finalEffects", effects), ("requests", toJson [([] : List String), [id]]),
    ("providerErrors", toJson ([] : List String))]

def observe := observeFor 33 originalCards
def observeFixed := observeFor 33 scriptedCards

end Unit33
