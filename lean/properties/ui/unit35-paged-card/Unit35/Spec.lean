import Unit35.Model
import Unit35.Original

/-! The rules of `spec/ui/unit35-paged-card.md` as theorems about the model.

`Unit35.Original.windowCards` is the original `2e39e70` (the code under test);
`Unit35.windowCards` is the fork `254a15c`, the `fixed` variant. A window is the list of
loaded events in log order. The rules are stated about the cards a window shows; C3 about
the series of windows as older pages are prepended. Where the original breaks a rule the
theorem is its negation, with the counterexample window, which the component comparison
`compare-windows.mjs` reproduces on the real assembler and Chat view. -/

open Lean Unit31 Unit34
open Model (LoggedCall LoggedResult)

namespace Unit35.Spec

def stateOf (r : LoggedResult) : String := if r.payload.failed then "error" else "ok"

/-- The loaded results, in log order, with the recovery code cold recovery wrote, if any. -/
def results (events : List CardEvent) : List (LoggedResult × Option String) :=
  events.filterMap fun | .finish r code => some (r, code) | _ => none

/-- C1: one card per loaded result, in log order, with that result's turn, call ID, state
and output. -/
def C1 (events : List CardEvent) (cards : List Rendered) : Prop :=
  cards.map (fun c => (c.turn, c.id, c.state, c.values)) =
    (results events).map fun (r, _) => (r.turn, r.payload.id, stateOf r, r.payload.values)

instance (events : List CardEvent) (cards : List Rendered) : Decidable (C1 events cards) := by
  unfold C1; infer_instance

/-- A result written by cold recovery (agent-loop README, failure and cancellation). -/
def recovered (code : Option String) : Bool :=
  code == some "TOOL_NOT_STARTED" || code == some "TOOL_OUTCOME_UNKNOWN"

/-- The same call: same turn, step and call ID, recorded before the result. -/
def sameCall (r : LoggedResult) (c : LoggedCall) : Bool := belongsTo r c

/-- C2: a card's head is its own call's start; a result cold recovery wrote takes its own
step's declaration while no start is loaded. Nothing is borrowed from another step that
reused the call ID. -/
def header (events : List CardEvent) (r : LoggedResult) (code : Option String) : Option LoggedCall :=
  let start := events.findSome? fun | .start c => if sameCall r c then some c else none | _ => none
  let decl := events.findSome? fun | .declare c => if sameCall r c then some c else none | _ => none
  start.or (if recovered code then decl else none)

def C2 (events : List CardEvent) (cards : List Rendered) : Prop :=
  cards.map (fun c => (c.name, c.args)) =
    (results events).map fun (r, code) =>
      let h := header events r code
      ((h.map LoggedCall.name).getD "", (h.map LoggedCall.arg).toList)

instance (events : List CardEvent) (cards : List Rendered) : Decidable (C2 events cards) := by
  unfold C2; infer_instance

/-! ### The fork satisfies C1 and C2 for every window -/

theorem find_start (events : List CardEvent) (r : LoggedResult) :
    (events.filterMap fun | .start c => some c | _ => none).find? (belongsTo r) =
      events.findSome? (fun | .start c => if sameCall r c then some c else none | _ => none) := by
  induction events with
  | nil => rfl
  | cons e es ih => cases e <;> simp [List.filterMap, List.find?, List.findSome?, sameCall, ih] <;> split <;> simp_all

theorem find_decl (events : List CardEvent) (r : LoggedResult) :
    (events.filterMap fun | .declare c => some c | _ => none).find? (belongsTo r) =
      events.findSome? (fun | .declare c => if sameCall r c then some c else none | _ => none) := by
  induction events with
  | nil => rfl
  | cons e es ih => cases e <;> simp [List.filterMap, List.find?, List.findSome?, sameCall, ih] <;> split <;> simp_all

theorem render_results (starts decls : List LoggedCall) (events : List CardEvent) :
    events.filterMap (fun
      | .finish r code =>
        let fallback := code == some "TOOL_NOT_STARTED" || code == some "TOOL_OUTCOME_UNKNOWN"
        some (pageCard starts (if fallback then decls else []) r)
      | _ => none) =
    (results events).map fun (r, code) => pageCard starts (if recovered code then decls else []) r := by
  induction events with
  | nil => rfl
  | cons e es ih => cases e <;> simp_all [List.filterMap, results, recovered]

/-- The fork renders each result through `pageCard` with the window's starts and, for a
recovered result, its declarations. -/
theorem fixed_cards (events : List CardEvent) :
    windowCards events = (results events).map fun (r, code) =>
      pageCard (events.filterMap fun | .start c => some c | _ => none)
        (if recovered code then events.filterMap (fun | .declare c => some c | _ => none) else []) r :=
  render_results _ _ events

theorem c1_fixed (events : List CardEvent) : C1 events (windowCards events) := by
  rw [fixed_cards]; unfold C1 results
  induction events with
  | nil => rfl
  | cons e es ih => cases e <;> simp_all [List.filterMap, pageCard, row, stateOf]

theorem c2_fixed (events : List CardEvent) : C2 events (windowCards events) := by
  rw [fixed_cards]; unfold C2
  simp only [List.map_map]
  congr 1
  funext ⟨r, code⟩
  simp only [Function.comp, pageCard, row, Model.effectiveHead, header]
  rw [find_start]
  by_cases h : recovered code
  · simp only [h, ite_true]; rw [find_decl]
  · simp [h]

/-- C3: after each prepend the shown cards are those of the whole loaded window; nothing
stale stays. The fork recomputes every window from what is loaded. -/
theorem c3_fixed (visible : List CardEvent) (page : List CardEvent) (rest : List (List CardEvent)) :
    (Unit35.windowSeries visible (page :: rest)).head? = some (windowCards (page ++ visible)) := rfl

/-! ### The original breaks C1 and C2 -/

def call (seq turn step : Nat) (id name arg : String) : LoggedCall := ⟨seq, turn, step, ⟨id⟩, name, arg⟩
def result (seq turn step : Nat) (sources : List Nat) (id value : String) (failed : Bool) : LoggedResult :=
  ⟨seq, turn, step, sources, ⟨⟨id⟩, failed, [value]⟩⟩

/-- Issue 4: two steps of one turn reuse call ID `a`. -/
def reused : List CardEvent :=
  [.declare (call 1 1 1 "a" "probe-first" "first"), .start (call 2 1 1 "a" "probe-first" "first"),
   .finish (result 3 1 1 [2] "a" "value-first" false) none,
   .declare (call 4 1 2 "a" "probe-second" "second"), .start (call 5 1 2 "a" "probe-second" "second"),
   .finish (result 6 1 2 [5] "a" "value-second" false) none]

/-- C1 fails on the original: the two results of `reused` show one merged card. -/
theorem c1_original_fails : ¬ ∀ events cards, Original.windowCards events = .ok cards → C1 events cards := by
  intro h
  have := h reused _ rfl
  revert this; decide

/-- Issue 3: cold recovery closed step 2's call `b` as `TOOL_OUTCOME_UNKNOWN`; its start is
not loaded, its declaration is. -/
def unknownOutcome : List CardEvent :=
  [.declare (call 1 1 1 "a" "probe-first" "first"), .start (call 2 1 1 "a" "probe-first" "first"),
   .finish (result 3 1 1 [2] "a" "value-first" false) none,
   .declare (call 4 1 2 "b" "probe-second" "second"),
   .finish (result 6 1 2 [5] "b" "value-second" true) (some "TOOL_OUTCOME_UNKNOWN")]

/-- C2 fails on the original: the recovered card shows no name or arguments although its
own declaration is loaded. -/
theorem c2_original_fails : ¬ ∀ events cards, Original.windowCards events = .ok cards → C2 events cards := by
  intro h
  have := h unknownOutcome _ rfl
  revert this; decide

/-- A window that loads a result before a start of the same call ID makes the original
assembler throw (also issue 4); no card is shown for any result. -/
theorem original_throws : Original.windowCards
    [.finish (result 3 1 1 [2] "a" "value-first" false) none, .declare (call 4 1 2 "a" "probe-second" "second"),
     .start (call 5 1 2 "a" "probe-second" "second"), .finish (result 6 1 2 [5] "a" "value-second" false) none] =
    .error "Error" := rfl

/-- C3 holds on the original wherever it does not throw: each window is recomputed. -/
theorem c3_original (visible page : List CardEvent) (rest : List (List CardEvent)) (cards : List Rendered)
    (ok : Original.windowCards (page ++ visible) = .ok cards) :
    (Original.windowSeries visible (page :: rest)).toOption.bind List.head? =
      (Original.windowSeries visible (page :: rest)).toOption.map (fun _ => cards) := by
  simp only [Original.windowSeries, ok, bind, Except.bind]
  cases Original.windowSeries (page ++ visible) rest <;> rfl

end Unit35.Spec
