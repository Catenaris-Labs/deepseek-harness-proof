import Unit31.Proofs
import Unit31.OriginalChat

/-! The rules of `spec/agents/unit31-same-turn-calls.md` as theorems about the model.

A batch's written history is its admission (`admitOriginal` for the original `2e39e70`,
`admit` for the fork `254a15c`, the `fixed` variant) followed by its results in any order;
`Model.replayable` is the v4 reader's lifecycle check. The Web cards are the original's
Chat view (`OriginalChat.logCards`) or the fork's (`chatCards`). Where the original breaks
a rule the theorem is its negation with the Web fixture's counterexample, which
`same-turn-calls.e2e.ts` reproduces on the real Host and Chrome. -/

open Lean
open Model (LoggedCall LoggedResult LoggedToolPayload)

namespace Unit31.Spec

def first : Model.ToolCallId := ⟨"unit31-first"⟩

/-- I1: whatever order the results settle in, the written history reads back. -/
def I1 (admission : List CallLogAction → List Model.ToolCallId → BatchAdmission) : Prop :=
  ∀ ids order, (admission [] ids).dispatch.Perm order →
    replayable [] ((admission [] ids).history ++ order.map settleId) = true

theorem i1_fixed : I1 admit := fun ids order same => admitted_batch_is_readable ids order same

/-- I1 fails on the original (issue 1): a batch repeating `unit31-first` writes a history
the reader rejects. -/
theorem i1_original_fails : ¬ I1 admitOriginal := by
  intro h
  have := h [first, first] [first, first] (List.Perm.refl _)
  simp [admitOriginal, replayable, first, settleId] at this

/-- I2: a batch repeating a call ID dispatches nothing and leaves the history as it was. -/
def I2 (admission : List CallLogAction → List Model.ToolCallId → BatchAdmission) : Prop :=
  ∀ history ids, ¬ ids.Nodup → (admission history ids).dispatch = [] ∧ (admission history ids).history = history

theorem i2_fixed : I2 admit := fun history ids bad =>
  ⟨duplicate_batch_runs_nothing history ids bad, by simp [admit, bad]⟩

/-- I2 fails on the original (issue 1): both calls of the repeated batch are dispatched. -/
theorem i2_original_fails : ¬ I2 admitOriginal := by
  intro h
  have := (h [] [first, first] (by simp)).1
  simp [admitOriginal] at this

/-- The Web fixture's two steps of one Turn reusing `unit31-first`: step 0 returns
`RESULT_ALPHA` before step 1 starts, step 1 fails with `RESULT_BETA`. -/
def a : LoggedCall := ⟨0, 0, 0, first, "unit31_probe", "ARG_ALPHA"⟩
def r : LoggedResult := ⟨1, 0, 0, [0], ⟨first, false, ["RESULT_ALPHA"]⟩⟩
def b : LoggedCall := ⟨2, 0, 1, first, "unit31_probe", "ARG_BETA"⟩
def t : LoggedResult := ⟨3, 0, 1, [2], ⟨first, true, ["RESULT_BETA"]⟩⟩

/-- I3: two steps reusing a call ID each show their own card and result. -/
def I3 (cards : List Card) : Prop := cards = [card a r.payload, card b t.payload]

instance (cards : List Card) : Decidable (I3 cards) := by unfold I3; infer_instance

theorem i3_fixed : I3 (chatCards [a, b] [r, t]) :=
  step_reuse_renders_own_results a b r t (by decide) rfl rfl

/-- I3 fails on the original (issue 4): the two steps share one card with the second
step's head and result. -/
theorem i3_original_fails : ¬ I3 ((OriginalChat.logCards [] [a, b] [r, t]).map Prod.fst) := by decide

theorem i3_original_card : (OriginalChat.logCards [] [a, b] [r, t]).map Prod.fst = [card b t.payload] := by decide

end Unit31.Spec
