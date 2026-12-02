import Unit34.Proofs

/-! The rules of `spec/recovery/unit34-unstarted-step.md` as theorems about the model.

The fork seed is `forkCut` and `repair`; cold recovery is `repair` over the scripted log
(`coldResults`). The cards are the original `2e39e70`'s Chat view (`originalCards`,
`forkCards false`, from `Unit31.OriginalChat`) or the fork `254a15c`'s (`scriptedCards`,
`forkCards true`, the `fixed` variant). Where the original breaks a rule the theorem is its
negation with a counterexample: the Web fixture, reproduced in Chrome, or a fork cut that
`compare-fork.mjs` reproduces on the real `buildForkSeed` and Chat assembler. -/

open Lean Unit31
open Model (LoggedCall LoggedResult)

namespace Unit34.Spec

/-- F1: the child inherits exactly the source events up to the boundary; the seed marker
follows at `boundary + 1`, and repairs start after it. -/
theorem f1_prefix (i : ForkInput) :
    forkCut i = ⟨i.declarations.filter (·.seq ≤ i.boundary), i.starts.filter (·.seq ≤ i.boundary),
      i.settled.filter (·.seq ≤ i.boundary), i.boundary + 2⟩ ∧
      (forkViewOf true i).getObjValD "marker" = toJson (i.boundary + 1) := ⟨rfl, rfl⟩

/-- F2: a started call without a result is closed as unknown, sourced from its start; a
declared, unstarted one as not started, with no source; a settled one is left. -/
theorem f2_classification (next : Nat) (d : LoggedCall)
    (rs : List LoggedResult) (ss : List LoggedCall) (open_ : rs.any (fun r => resultKey r == key d) = false) :
    repair ss rs next [d] = [.appendResult (missing next d (ss.find? (fun c => key c == key d)))] := by
  simp [repair, open_]

theorem f2_settled_left (ss : List LoggedCall) (rs : List LoggedResult) (next : Nat) (d : LoggedCall)
    (settled : rs.any (fun r => resultKey r == key d) = true) : repair ss rs next [d] = [] := by
  simp [repair, settled]

theorem f2_cold (s : SplitScript) :
    coldResults s = [(scriptedPrefix s).2.2, if s.secondStarted then ⟨5, 1, 2, [4], ⟨s.id, true, ["unknown"]⟩⟩
      else ⟨5, 1, 2, [], ⟨s.id, true, ["notStarted"]⟩⟩] := by
  cases h : s.secondStarted <;> simp [coldResults, scriptedPrefix, repair, key, resultKey, missing, h]

/-- F3 on the restored Web cards: one card per step, with its own step's tool and argument. -/
def F3 (s : SplitScript) (cards : List (Card × List String)) : Prop :=
  cards.map (fun (c, args) => (c.name, c.state, args, c.values)) =
    [(s.firstTool, "ok", [s.firstArg], [s.firstValue]),
     (s.secondTool, "error", [s.secondArg], [if s.secondStarted then "unknown" else "notStarted"])]

instance (s : SplitScript) (cards : List (Card × List String)) : Decidable (F3 s cards) := by
  unfold F3; infer_instance

theorem f3_fixed (s : SplitScript) : F3 s (scriptedCards s) := by
  cases h : s.secondStarted <;> simp [F3, scriptedCards, coldResults, scriptedPrefix, repair, webCards, key,
    resultKey, missing, headFor, writeResult, stepKey, Model.occurrence, card, h]

/-- The Web fixture: the second step is declared, never started. -/
def fixture : SplitScript :=
  ⟨⟨"u34-reused"⟩, "unit32_probe", "unit32_probe", "ARG_ALPHA", "ARG_FRESH", "RESULT_ALPHA", false⟩

/-- F3 fails on the original (issues 3 and 4): one card, with no tool or argument. -/
theorem f3_original_fails : ¬ ∀ s, F3 s (originalCards s) := by
  intro h
  have := h fixture
  revert this; decide

theorem f3_original_card :
    (originalCards fixture).map (fun (c, args) => (c.name, c.state, args, c.values)) =
      [("", "error", [], ["notStarted"])] := by decide

/-! F3 on the fork seed, for the comparison's parents: two settled steps whose calls use
the same ID or different IDs, cut at every boundary. -/

def call (seq step : Nat) (id name arg : String) : LoggedCall := ⟨seq, 1, step, ⟨id⟩, name, arg⟩

def parent (same : Bool) (boundary : Nat) : ForkInput :=
  let second := if same then "same" else "different"
  ⟨[call 2 1 "same" "tool-0" "a0", call 7 2 second "tool-1" "a1"],
   [call 3 1 "same" "tool-0" "a0", call 8 2 second "tool-1" "a1"],
   [⟨4, 1, 1, [3], ⟨⟨"same"⟩, false, ["result-1"]⟩⟩, ⟨9, 1, 2, [8], ⟨⟨second⟩, false, ["result-2"]⟩⟩], boundary⟩

/-- F3 for a fork: the child's cards are its results in order, each named and argued by its
own step's start, or by its declaration when the start is past the cut. -/
def ownHead (i : ForkInput) (r : LoggedResult) : Option LoggedCall :=
  let c := forkCut i
  (c.starts.find? (fun s => key s == resultKey r)).or (c.declarations.find? (fun d => key d == resultKey r))

def childResults (i : ForkInput) : List LoggedResult :=
  let c := forkCut i
  c.settled ++ (repair c.starts c.settled c.next c.declarations).filterMap (fun | .appendResult r => some r | _ => none)

def F3Fork (i : ForkInput) (cards : List (Card × List String)) : Prop :=
  cards.map (fun (c, args) => (c.id, c.name, args)) =
    (childResults i).map fun r => (r.payload.id, ((ownHead i r).map LoggedCall.name).getD "", ((ownHead i r).map LoggedCall.arg).toList)

instance (i : ForkInput) (cards : List (Card × List String)) : Decidable (F3Fork i cards) := by
  unfold F3Fork; infer_instance

theorem f3_fork_fixed : ∀ same : Bool, ∀ b < 12, F3Fork (parent same b) (forkCards true (parent same b)) := by
  decide

/-- F3 fails on the original's fork view: cut after the second declaration, the two steps
of one call ID show one card without a head. -/
theorem f3_fork_original_fails : ¬ F3Fork (parent true 7) (forkCards false (parent true 7)) := by decide

/-- F4: recovery appends results only; it never dispatches a call. -/
theorem f4_no_execution (ss : List LoggedCall) (rs : List LoggedResult) (ds : List LoggedCall) (next : Nat)
    (c : LoggedCall) : .dispatch c ∉ repair ss rs next ds := recovery_never_dispatches ss rs ds next c

end Unit34.Spec
