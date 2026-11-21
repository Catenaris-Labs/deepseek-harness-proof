/-
Unit 4: what runs must be what is logged and what observers see
(DeepSeek Harness 2e39e70). Written from `../RULES.md`, rule A4, which follows
from A1–A3.

The rules say what must hold, not how a rewrite attempt is handled (ignored,
thrown, failed call), so this is a judge: `Spec input output` is decidable and
`judge` reports the first violated clause. The theorems state A4 in terms of
`Spec`, so a run the judge accepts satisfies them.
-/
import Lean.Data.Json

open Lean

namespace Unit4

inductive Action | keep | replaceArgs | mutateArgs | replaceName
  deriving DecidableEq, Repr

instance : FromJson Action where
  fromJson? j := do
    match ← j.getStr? with
    | "keep" => pure .keep
    | "replaceArgs" => pure .replaceArgs
    | "mutateArgs" => pure .mutateArgs
    | "replaceName" => pure .replaceName
    | s => throw s!"unknown action {s}"

structure Input where
  pre : Action
  guard : Action
  wrapper : Action
  post : Action
  deriving FromJson, Repr

structure Output where
  executedTool : Option String
  executedText : Option String
  loggedTool : Option String
  loggedText : Option String
  observedTool : Option String
  observedText : Option String
  renderedText : Option String
  isError : Bool
  code : Option String
  deriving FromJson, Repr

/-- The call the model sent (RULES.md: `echo {"text":"hi"}`). -/
def sentTool : String := "echo"
def sentText : String := "hi"

def allKeep (i : Input) : Bool :=
  i.pre == .keep && i.guard == .keep && i.wrapper == .keep && i.post == .keep

/-- Each clause of A4 with the reason reported when it fails. -/
def clauses (i : Input) (o : Output) : List (Bool × String) := [
  (o.loggedTool == some sentTool && o.loggedText == some sentText,
    "the tool/call log does not record the call the model sent"),
  (o.executedTool.isNone || (o.executedTool == o.loggedTool && o.executedText == o.loggedText),
    s!"executed {repr o.executedTool} {repr o.executedText} but logged {repr o.loggedTool} {repr o.loggedText}"),
  (o.observedTool == o.loggedTool && o.observedText == o.loggedText,
    s!"tools/result observer saw {repr o.observedTool} {repr o.observedText} but the log has {repr o.loggedTool} {repr o.loggedText}"),
  (o.renderedText.isNone || o.renderedText == o.loggedText,
    s!"the model is shown {repr o.renderedText} for a call logged with {repr o.loggedText}"),
  (!allKeep i || (o.executedTool == some sentTool && o.executedText == some sentText && !o.isError),
    "with no extension acting, the call did not run as sent")]

def Spec (i : Input) (o : Output) : Prop := (clauses i o).all (·.1) = true

instance (i : Input) (o : Output) : Decidable (Spec i o) := by unfold Spec; infer_instance

def judge (i : Input) (o : Output) : Option String :=
  ((clauses i o).find? (!·.1)).map (·.2)

theorem judge_none_iff (i : Input) (o : Output) : judge i o = none ↔ Spec i o := by
  simp [judge, Spec, List.find?_eq_none, List.all_eq_true]

/-- A4: whatever the extensions do, a call that ran is the call that was logged. -/
theorem ran_as_logged (i : Input) (o : Output) (h : Spec i o) (t : String)
    (hr : o.executedTool = some t) :
    o.executedTool = o.loggedTool ∧ o.executedText = o.loggedText := by
  simp [Spec, clauses, hr] at h
  obtain ⟨_, h2, _⟩ := h
  simp_all

/-- A4: what ran is what the model sent. -/
theorem ran_as_sent (i : Input) (o : Output) (h : Spec i o) (t : String)
    (hr : o.executedTool = some t) :
    t = sentTool ∧ o.executedText = some sentText := by
  have ⟨h1, h2⟩ := ran_as_logged i o h t hr
  simp [Spec, clauses] at h
  obtain ⟨⟨hl1, hl2⟩, _⟩ := h
  constructor
  · rw [hr, hl1] at h1; simpa using h1
  · rw [h2, hl2]

/-- A4: observers always see the logged call. -/
theorem observed_as_logged (i : Input) (o : Output) (h : Spec i o) :
    o.observedTool = o.loggedTool ∧ o.observedText = o.loggedText := by
  simp [Spec, clauses] at h
  obtain ⟨_, _, h3, _⟩ := h
  simpa using h3

end Unit4
