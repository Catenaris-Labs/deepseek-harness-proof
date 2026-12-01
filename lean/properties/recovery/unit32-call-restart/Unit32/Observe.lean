import Unit32.Model

/-! The semantic model's prediction of the Web restart observation for one scenario.
Checkpoints come from `restartSteps` and cards from `predictedCards`, each card with the
argument of the call it shows. A restart replays nothing: no tool body or model request
follows the reopen. The full turn projections (`before`, `cold`, `after`) are left to the
rule judge, since they carry Host sequence numbers. -/

open Lean Unit31

namespace Unit32

structure ObserveInput where
  scenario : CallRestartScenario
  deriving FromJson

def withArgs (cards : List Card) (args : List String) : Json :=
  toJson ((cards.zip args).map fun (c, a) => (toJson c).setObjVal! "args" (toJson [a]))

def request (generation : Nat) (prompt : String) (results : List String) (extra : List (String × Json) := []) : Json :=
  Json.mkObj ([("generation", toJson generation), ("prompt", toJson prompt), ("results", toJson results)] ++ extra ++
    [("foreignResults", toJson (0 : Nat))])

def observe (i : ObserveInput) : Json :=
  let id := "u32-reused"
  let rejected := i.scenario == .rejected
  let (restored, final) := match predictedCards i.scenario with
    | [r, f] => (r, f)
    | _ => (none, none)
  let cardArgs := if rejected then [] else ["ARG_ALPHA", "ARG_BETA"]
  let cards := withArgs (restored.getD []) cardArgs
  let effects := toJson (cardArgs.map fun a => [toJson "first", toJson id, toJson a])
  let prompt := if rejected then "U32 reject duplicate batch" else "U32 run split steps"
  let fresh := "U32 continue after restart"
  let continued := [("earlierPrompts", toJson (1 : Nat)), ("earlierTools", toJson (0 : Nat))]
  Json.mkObj [
    ("frames", toJson (restartSteps i.scenario)),
    ("servedBeforeCrash", toJson true), ("crashPreserved", toJson true), ("coldEqualsDisk", toJson true),
    ("newProcess", toJson true), ("effectsBeforeCrash", effects), ("effectsAfterReopen", effects),
    ("requests", toJson (if rejected then [request 1 prompt []]
      else [request 1 prompt [], request 1 prompt ["RESULT_ALPHA"], request 1 prompt ["RESULT_ALPHA", "RESULT_BETA"]])),
    ("requestsAfterReopen", toJson (0 : Nat)),
    ("followup", if rejected then Json.mkObj [("sameSession", toJson true), ("newRequestId", toJson true),
        ("accepted", toJson true), ("effects", toJson [[toJson "second", toJson id, toJson "ARG_FRESH"]]),
        ("requests", toJson [request 2 fresh [] continued, request 2 fresh ["RESULT_FRESH"] continued])]
      else Json.null),
    ("finalServed", toJson true), ("prefixKept", toJson true),
    ("requestIds", toJson (if rejected then [0, 1] else [(0 : Nat)])),
    ("warmCards", cards), ("coldCards", cards), ("refreshed", cards),
    ("finalCards", withArgs (final.getD []) (if rejected then ["ARG_FRESH"] else cardArgs)),
    ("providerErrors", toJson ([] : List String))]

end Unit32
