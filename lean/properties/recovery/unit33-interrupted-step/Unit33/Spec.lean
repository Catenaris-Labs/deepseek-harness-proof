import Unit33.Proofs

/-! The rules of `spec/recovery/unit33-interrupted-step.md` as theorems about the model.

The cold log is `scriptedPrefix` plus `coldResults`; recovery is `plan`; adoption and the
restarts are `Unit31.recoveryStep`. The Web cards are `originalCards` for the original
`2e39e70` (the code under test) and `scriptedCards` for the fork `254a15c` (the `fixed`
variant). Where the original breaks a rule the theorem is its negation with the
counterexample, the unit's own fixture, which the Web comparison reproduces in Chrome. -/

open Lean Unit31
open Model (LoggedCall LoggedResult)

namespace Unit33.Spec

/-- The fixture: two steps of one Turn call `unit32_probe` with `u33-reused`; the second
body returned before the crash. -/
def fixture : SplitScript :=
  ⟨⟨"u33-reused"⟩, "unit32_probe", "unit32_probe", "ARG_ALPHA", "ARG_FRESH", "RESULT_ALPHA", true⟩

def starts (s : SplitScript) := (scriptedPrefix s).2.1
def settled (s : SplitScript) := (scriptedPrefix s).2.2

/-- U1: cold recovery keeps the recorded result first, with its source the first start. -/
theorem u1_settled_kept (s : SplitScript) :
    (coldResults s).head? = some (settled s) ∧ (settled s).sources = [1] ∧
      (starts s).head?.map LoggedCall.seq = some 1 := ⟨rfl, rfl, rfl⟩

/-- U2: the second start's missing result is appended as unknown, sourced from that start. -/
theorem u2_unknown_appended (s : SplitScript) (started : s.secondStarted = true) :
    coldResults s = [settled s, ⟨5, 1, 2, [4], ⟨s.id, true, ["unknown"]⟩⟩] := by
  simp [coldResults, settled, scriptedPrefix, plan, started, unknown, Model.missingToolResult]

/-- U3: recovery dispatches nothing; it only appends results. -/
theorem u3_no_replay (s : SplitScript) (c : LoggedCall) :
    .dispatch c ∉ plan [settled s] 5 (starts s) := no_automatic_dispatch _ _ _ _

/-- U4: one card per step, the first ok with its result, the second an error whose outcome
is unknown, each with its own tool and argument. -/
def U4 (s : SplitScript) (cards : List (Card × List String)) : Prop :=
  cards.map (fun (c, args) => (c.name, c.state, args, c.values)) =
    [(s.firstTool, "ok", [s.firstArg], [s.firstValue]), (s.secondTool, "error", [s.secondArg], ["unknown"])]

instance (s : SplitScript) (cards : List (Card × List String)) : Decidable (U4 s cards) := by
  unfold U4; infer_instance

theorem u4_fixed (s : SplitScript) (started : s.secondStarted = true) : U4 s (scriptedCards s) := by
  simp [U4, scriptedCards, coldResults, scriptedPrefix, plan, started, unknown, owner, card,
    Model.missingToolResult]

/-- U4 fails on the original (issue 4): the two steps share one card, headed by the second
start and showing only the unknown outcome. -/
theorem u4_original_fails : ¬ ∀ s, s.secondStarted = true → U4 s (originalCards s) := by
  intro h
  have := h fixture rfl
  revert this; decide

theorem u4_original_merges :
    (originalCards fixture).map (fun (c, args) => (c.name, c.state, args, c.values)) =
      [("unit32_probe", "error", ["ARG_FRESH"], ["unknown"])] := by decide

/-- The unit's recovery run: crash, cold read, adoption, refresh, a second crash and a
third cold read. -/
def ops : List RecoveryAction := [.barrier, .kill, .coldRead, .adopt, .refresh, .kill, .coldRead]

def views : List RepairView := (ops.foldl (fun acc op => acc ++ [recoveryStep (acc.getLast?.getD ⟨false, false⟩) op]) [])

/-- U5: before adoption the repair is only in the reader's view; adoption makes it durable;
the third Host reads the same repaired log. -/
theorem u5_adoption (s : SplitScript) :
    views = [⟨false, false⟩, ⟨false, false⟩, ⟨false, true⟩, ⟨true, true⟩, ⟨true, true⟩, ⟨true, true⟩, ⟨true, true⟩] ∧
      plan (coldResults s) 6 (starts s) = [] := by
  refine ⟨by decide, ?_⟩
  cases h : s.secondStarted <;>
    simp [coldResults, starts, scriptedPrefix, plan, h, unknown, Model.missingToolResult]

end Unit33.Spec
