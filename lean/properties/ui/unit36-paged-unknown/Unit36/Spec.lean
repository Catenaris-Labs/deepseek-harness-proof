import Unit36.Model
import Unit35.Original
import Unit34.Spec

/-! The rules of `spec/ui/unit36-paged-unknown.md` as theorems about the model.

Recovery is unit 34's `repair` over the scripted log; the paging stages are `pagePlan`. The
cards are the original `2e39e70`'s Chat view (`Unit35.Original.browserPages`,
`Unit34.originalCards`) or the fork `254a15c`'s (`Unit35.browserPages`,
`Unit34.scriptedCards`, the `fixed` variant). The stages of one paging shape are: the
opening page, for a split the middle page, the whole history, and, for a split, the Host's
own snapshot and its whole history after a reload. Where the original breaks a rule the
theorem is its negation with the paging shape that shows it, which the Web comparison
reproduces in Chrome. -/

open Lean Unit31 Unit34 Unit35
open Model (LoggedCall LoggedResult)

namespace Unit36.Spec

/-- The fixture: the second step's body returned before the crash. -/
def fixture : SplitScript :=
  ⟨⟨"u33-reused"⟩, "unit36_first_probe", "unit32_probe", "ARG_ALPHA", "ARG_FRESH", "RESULT_ALPHA", true⟩

inductive Mode | together | separate | declarationOnly
  deriving DecidableEq

def script : Mode → PageScript
  | .together => ⟨fixture, false, false⟩
  | .separate => ⟨fixture, true, false⟩
  | .declarationOnly => ⟨fixture, true, true⟩

def fixedStages (m : Mode) : List (List Rendered) := browserPages (script m)

def originalStages (m : Mode) : List (List Rendered) :=
  match Original.browserPages (script m) with
  | .ok stages => stages
  | .error _ => []

/-- The original's paging never throws for these shapes. -/
theorem original_no_error (m : Mode) : (Original.browserPages (script m)).toOption.isSome := by
  cases m <;> decide

abbrev View := String × String × List String × List String

def view (c : Rendered) : View := (c.name, c.state, c.args, c.values)

def firstCard : View := ("unit36_first_probe", "ok", ["ARG_ALPHA"], ["RESULT_ALPHA"])
def ownCard : View := ("unit32_probe", "error", ["ARG_FRESH"], ["unknown"])

/-- N1: cold recovery keeps the first result and appends the unknown one, sourced from the
second start; it dispatches nothing. -/
theorem n1_recovery : coldResults fixture =
    [⟨2, 1, 1, [1], ⟨⟨"u33-reused"⟩, false, ["RESULT_ALPHA"]⟩⟩, ⟨5, 1, 2, [4], ⟨⟨"u33-reused"⟩, true, ["unknown"]⟩⟩] :=
  Unit34.Spec.f2_cold fixture

theorem n1_no_replay (c : LoggedCall) :
    .dispatch c ∉ repair (scriptedPrefix fixture).2.1 [(scriptedPrefix fixture).2.2] 5 (scriptedPrefix fixture).1 :=
  Unit34.Spec.f4_no_execution _ _ _ _ c

/-- N2: with only the unknown result loaded, the card is an error with an empty head. -/
def N2 (stages : List (List Rendered)) : Prop :=
  (stages.head?.map (·.map view)) = some [("", "error", [], ["unknown"])]

instance (stages : List (List Rendered)) : Decidable (N2 stages) := by unfold N2; infer_instance

theorem n2_fixed (m : Mode) : N2 (fixedStages m) := by cases m <;> decide
theorem n2_original (m : Mode) : N2 (originalStages m) := by cases m <;> decide

/-- N3: once the second step's declaration is loaded, its card shows that step's own tool
and argument, still unknown, and no card for the first step. -/
def N3 (m : Mode) (stages : List (List Rendered)) : Prop :=
  m ≠ .together → (stages[1]?.map (·.map view)) = some [ownCard]

instance (m : Mode) (stages : List (List Rendered)) : Decidable (N3 m stages) := by unfold N3; infer_instance

theorem n3_fixed (m : Mode) : N3 m (fixedStages m) := by cases m <;> decide

/-- N3 fails on the original (issue 3) when only the declaration is loaded: the card keeps
an empty head. -/
theorem n3_original_fails : ¬ ∀ m, N3 m (originalStages m) := by
  intro h
  have := h .declarationOnly
  revert this; decide

theorem n3_original_separate : N3 .separate (originalStages .separate) := by decide

/-- N4: with the whole history loaded, after a reload and in the restored view, one card
per step. -/
def wholeStages (m : Mode) (stages : List (List Rendered)) : List (Option (List Rendered)) :=
  if m = .together then [stages[1]?] else [stages[2]?, stages[4]?]

def N4 (m : Mode) (stages : List (List Rendered)) (restored : List (Card × List String)) : Prop :=
  (wholeStages m stages).all (·.map (·.map view) == some [firstCard, ownCard]) = true ∧
    restored.map (fun (c, args) => (c.name, c.state, args, c.values)) = [firstCard, ownCard]

instance (m : Mode) (stages : List (List Rendered)) (restored : List (Card × List String)) :
    Decidable (N4 m stages restored) := by unfold N4; infer_instance

theorem n4_fixed (m : Mode) : N4 m (fixedStages m) (scriptedCards fixture) := by cases m <;> decide

/-- N4 fails on the original in every paging shape (issue 4): the two steps share one card,
headed by the second step. -/
theorem n4_original_fails (m : Mode) : ¬ N4 m (originalStages m) (originalCards fixture) := by
  cases m <;> decide

theorem n4_original_merged : (originalCards fixture).map (fun (c, args) => (c.name, c.state, args, c.values)) =
    [ownCard] := by decide

end Unit36.Spec
