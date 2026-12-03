import Unit32.Proofs
import Unit32.Observe

/-! The rules of `spec/recovery/unit32-call-restart.md` as theorems about the model.

Cold reading is `recover` (the fork `254a15c`, the `fixed` variant) and `Model.replayable`
over the original `2e39e70`'s written lifecycle (`batchLifecycle (originalTurn _)`). Cards
are `chatCards` for the fork and `Unit31.OriginalChat.logCards` for the original. Where the
original breaks a rule the theorem is its negation with the unit's own scenario, which
`call-restart.e2e.ts` reproduces on two real Host processes and Chrome. -/

open Lean Unit31
open Model (LoggedCall LoggedResult)

namespace Unit32.Spec

def id := "u32-reused"

/-- The fork's rejected first Turn: the repeated batch is written as an attempt only. -/
def rejectedTurn : RestartedTurn := ⟨1, "INVALID_RESPONSE", [[id, id]], [], []⟩

/-- K1: the new Host reads the written history back. -/
theorem k1_fixed : recover [rejectedTurn] = some ⟨2, []⟩ := by decide

/-- K1 fails on the original (issue 1): the rejected scenario's assistant message
advertises one call ID twice, and the reader refuses the log. -/
theorem k1_original_fails : replayable [] (batchLifecycle (originalTurn .rejected)) = false := by decide

/-- K2: reopening the session on a new Host re-runs no tool body and sends no model request;
the effects are the ones written before the crash. -/
def K2 (o : Json) : Prop :=
  o.getObjValD "effectsAfterReopen" = o.getObjValD "effectsBeforeCrash" ∧
    o.getObjValD "requestsAfterReopen" = toJson (0 : Nat)

theorem k2_fixed (s : CallRestartScenario) : K2 (observeFixed ⟨s⟩) := by
  cases s <;> exact ⟨rfl, rfl⟩

/-- On the original the split session reopens the same way; the rejected one cannot be
read back at all (K1 above), so nothing is reopened. -/
theorem k2_original_split : K2 (observeOriginal ⟨.split⟩) := ⟨rfl, rfl⟩

/-- K4 on the fork: the rejected batch runs no tool body; the next Turn may reuse the
rejected ID, runs once and adds one card. -/
theorem k4_fixed (v : View) (previous : recover [] = some v) :
    let n := v.nextTurn + 1
    let c : LoggedCall := ⟨2, n, 1, ⟨id⟩, "unit32_probe", "ARG_FRESH"⟩
    let r : LoggedResult := ⟨3, n, 1, [2], ⟨⟨id⟩, false, ["RESULT_FRESH"]⟩⟩
    recover (([] ++ [⟨v.nextTurn, "INVALID_RESPONSE", [[id, id]], [], []⟩]) ++ [⟨n, "completed", [], [c], [r]⟩]) =
      some ⟨n + 1, v.cards ++ [card c r.payload]⟩ :=
  completed_followup_reuses_rejected_id [] v previous id "unit32_probe" "ARG_FRESH" "RESULT_FRESH" 2 1

/-- K4 fails on the original (issue 1): both calls of the repeated batch run, and the Turn
ends `INVALID_REQUEST`, not `INVALID_RESPONSE`. -/
def K4Rejected (t : RestartedTurn) : Prop := t.calls = [] ∧ t.terminal = "INVALID_RESPONSE"

instance (t : RestartedTurn) : Decidable (K4Rejected t) := by unfold K4Rejected; infer_instance

theorem k4_fixed_rejected : K4Rejected rejectedTurn := by decide
theorem k4_original_fails : ¬ K4Rejected (originalTurn .rejected) := by decide

/-- K3: the split scenario's two steps reusing one call ID each keep their own card. -/
def a : LoggedCall := ⟨2, 1, 1, ⟨id⟩, "unit32_probe", "ARG_ALPHA"⟩
def b : LoggedCall := ⟨6, 1, 2, ⟨id⟩, "unit32_probe", "ARG_BETA"⟩
def r : LoggedResult := ⟨3, 1, 1, [2], ⟨⟨id⟩, false, ["RESULT_ALPHA"]⟩⟩
def s : LoggedResult := ⟨7, 1, 2, [6], ⟨⟨id⟩, true, ["RESULT_BETA"]⟩⟩

theorem split_turn : originalTurn .split = ⟨1, "completed", [], [a, b], [r, s]⟩ := by decide

def K3 (cards : List Card) : Prop := cards = [card a r.payload, card b s.payload]

instance (cards : List Card) : Decidable (K3 cards) := by unfold K3; infer_instance

theorem k3_fixed : K3 (chatCards [a, b] [r, s]) := by decide

theorem k3_fixed_recovered : recover [⟨1, "completed", [], [a, b], [r, s]⟩] = some ⟨2, [card a r.payload, card b s.payload]⟩ := by
  decide

/-- K3 fails on the original (issue 4): the two steps share one card, with the second
step's head and result. -/
theorem k3_original_fails : ¬ K3 ((OriginalChat.logCards [] [a, b] [r, s]).map Prod.fst) := by decide

theorem k3_original_card : (OriginalChat.logCards [] [a, b] [r, s]).map Prod.fst = [card b s.payload] := by decide

end Unit32.Spec
