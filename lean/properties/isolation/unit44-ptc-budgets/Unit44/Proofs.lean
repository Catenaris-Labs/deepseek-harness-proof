import Unit44.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit44

attribute [local simp] Model.clipBudget

theorem bounded (n limit : Nat) : retained n limit ≤ limit := Nat.min_le_right ..

theorem short_preserved (n limit : Nat) (h : n ≤ limit) : retained n limit = n := Nat.min_eq_left h

theorem overflows (n limit : Nat) (h : limit < n) : retained n limit < n := Nat.lt_of_le_of_lt (bounded n limit) h

theorem prefix_cost_bounded (weight : α → Nat) (xs : List α) (budget : Nat) :
    ((fitPrefix weight budget xs).map weight).sum ≤ budget := by
  induction xs generalizing budget with
  | nil => simp [fitPrefix]
  | cons x xs ih =>
    by_cases fits : weight x ≤ budget
    · simp [fitPrefix, fits]
      have := ih (budget - weight x)
      omega
    · simp [fitPrefix, fits]

theorem retained_in_original_order (weight : α → Nat) (xs : List α) (budget : Nat) :
    (fitPrefix weight budget xs).IsPrefix xs := by
  induction xs generalizing budget with
  | nil => simp [fitPrefix]
  | cons x xs ih =>
    by_cases fits : weight x ≤ budget
    · obtain ⟨tail, eq⟩ := ih (budget - weight x)
      exact ⟨tail, by simp [fitPrefix, fits, eq]⟩
    · simp [fitPrefix, fits]

theorem deadline_seals_callbacks_and_text (s : Program) (events : List RunEvent) (closed : s.timedOut) :
    events.foldl advance s = s := by
  induction events with
  | nil => rfl
  | cons e es ih => simpa [advance, closed] using ih

theorem sealed_ledger_ignores_further_prints (s : TextLedger) (entries : List String)
    (closed : s.truncated = true) : entries.foldl offerText s = s := by
  induction entries with
  | nil => rfl
  | cons e rest ih => simpa [offerText,closed] using ih

def callbackDeadlineRefinement : Smh.Refinement
    (⟨{},advance⟩ : Smh.Machine Program RunEvent) Model.liveOutput where
  state s := (!s.timedOut,s.calls)
  event | .callback label => some (.write label) | .deadline => some .stop | .print _ => none
  init := rfl
  step s e := by cases h : s.timedOut <;> cases e <;> simp [advance,Model.liveOutput,h]

def sessionDeadlines (k : Model.CardOccurrence) : Smh.Refinement
    (Model.inFlightProtocol k {} (fun e : Model.OutputOp => match e with
      | .write x => .callback x | .stop => .deadline))
    Model.liveOutput where
  state s := (s.val.surfaces k).callbacks
  event := some
  init := rfl
  step s e := by
    cases e <;> simp [Model.inFlightProtocol,s.property,Model.sessionStep,Model.surfaceStep,Model.putAt]

theorem sessionDeadlinesMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks (Model.whenLive k (sessionDeadlines k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

private def sessionDeadlinesDecoder (k : Model.CardOccurrence) : Model.LiveDecoderFor (sessionDeadlines k) where
  read
    | .signal j (.callback v) => if j = k then some (.write v) else none
    | .signal j .deadline => if j = k then some .stop else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; cases x <;> simp

def sessionDeadlinesExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine
    (Model.liveExecution k (Model.surfaceSlice k) (sessionDeadlines k) (sessionDeadlinesDecoder k)) :=
  Model.liveExecutionProjection k (Model.surfaceSlice k) (sessionDeadlines k) (sessionDeadlinesMixed k) (sessionDeadlinesDecoder k)

theorem callbackDeadlineRefinementInHost :
    Model.HostSubstitution (callbackDeadlineRefinement) :=
  Model.substituteInHost _

theorem sessionDeadlinesInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionDeadlinesExecution k)) :=
  Model.replayInHost _

end Unit44
