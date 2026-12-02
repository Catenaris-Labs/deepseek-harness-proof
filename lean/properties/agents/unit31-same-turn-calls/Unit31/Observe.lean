import Unit31.Model
import Unit31.OriginalChat

/-! The semantic model's prediction of the Web batch observation for one layout, for the
original `2e39e70` or the fork `254a15c` (the `fixed` variant).

The original dispatches every declared call (`admitOriginal`), so a batch repeating a call
ID runs both calls and writes a history the v4 reader rejects (`Model.replayable`); its
Chat view keys cards by call ID (`OriginalChat`). The fork rejects such a batch (`admit`,
`rejectedBatchSteps`, `judgeRejection`); otherwise each call keeps its own step, result and
card (`chatCards`, `judge`). Turns and steps are reported relative to the first call,
results by the index of the call they cite. -/

open Lean

open Model (LoggedCall LoggedResult LoggedToolPayload)

namespace Unit31

structure ObserveInput where
  layout : String
  reuse : Bool
  deriving FromJson

def payloadJson (p : LoggedToolPayload) : Json :=
  Json.mkObj [("id", toJson p.id), ("failed", toJson p.failed), ("values", toJson p.values)]

inductive Variant | original | fixed
  deriving DecidableEq

def observeVariant (v : Variant) (i : ObserveInput) : Json :=
  let split := i.layout == "steps"
  let first : Model.ToolCallId := ⟨"unit31-first"⟩
  if i.reuse && !split && v == .fixed then
    let ids := [first, first]
    let plan := admit [] ids
    Json.mkObj [("rejected", toJson true), ("frames", toJson (rejectedBatchSteps ids)),
      ("attempts", toJson [ids]), ("advertised", toJson (plan.history.map Model.CallLogAction.id)),
      ("dispatched", toJson plan.dispatch), ("results", toJson ([] : List String)),
      ("terminal", toJson "INVALID_RESPONSE"), ("readable", toJson true), ("cards", toJson [0, (0 : Nat)])]
  else
    let idB : Model.ToolCallId := if i.reuse then first else ⟨"unit31-second"⟩
    -- A batch logs both starts, then both results; split steps log the first result
    -- before the second start.
    let a : LoggedCall := ⟨0, 0, 0, first, "unit31_probe", "ARG_ALPHA"⟩
    let b : LoggedCall := ⟨if split then 2 else 1, 0, if split then 1 else 0, idB, "unit31_probe", "ARG_BETA"⟩
    let p : LoggedToolPayload := ⟨first, false, ["RESULT_ALPHA"]⟩
    let q : LoggedToolPayload := ⟨idB, true, ["RESULT_BETA"]⟩
    let r : LoggedResult := ⟨if split then 1 else 2, a.turn, a.step, [a.seq], p⟩
    let t : LoggedResult := ⟨3, b.turn, b.step, [b.seq], q⟩
    let results := [r, t]
    let cards := match v with
      | .fixed => chatCards [a, b] results
      | .original => (OriginalChat.logCards [] [a, b] results).map Prod.fst
    let call (c : LoggedCall) := Json.mkObj [("turn", toJson c.turn), ("step", toJson c.step), ("id", toJson c.id),
      ("name", toJson c.name), ("arg", toJson c.arg)]
    let audit (r : LoggedResult) (source : Nat) := Json.mkObj [("turn", toJson r.turn), ("step", toJson r.step),
      ("source", toJson source), ("payload", payloadJson r.payload)]
    let actions : List CallLogAction := if split then [⟨true, a.id⟩, ⟨false, a.id⟩, ⟨true, b.id⟩, ⟨false, b.id⟩]
      else (admitOriginal [] [a.id, b.id]).history ++ [⟨false, a.id⟩, ⟨false, b.id⟩]
    Json.mkObj [("rejected", toJson false), ("calls", Json.arr #[call a, call b]),
      ("audit", Json.arr #[audit r 0, audit t 1]),
      ("ordered", toJson true), ("model", Json.arr #[payloadJson p, payloadJson q]),
      ("shown", toJson cards), ("reloaded", toJson cards), ("readable", toJson (Model.replayable [] actions)),
      ("actions", Json.arr (actions.map fun e => Json.mkObj [("advertise", toJson e.advertise), ("id", toJson e.id)]).toArray)]

def observe := observeVariant .original

end Unit31
