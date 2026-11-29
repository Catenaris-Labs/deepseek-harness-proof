import Model.Cards
import Model.Core

namespace Model

theorem raw_key_overwrites_first (a b : CardOccurrence) (x y : α) (reuse : a.callId = b.callId) :
    (cards CardOccurrence.callId α).run (cardHistory a b x y) a.callId = some ⟨a, some y⟩ := by
  simp [Smh.Machine.run, Smh.Machine.runFrom, cards, cardHistory, putAt, reuse]

theorem occurrence_preserves_both (a b : CardOccurrence) (x y : α) (distinct : a ≠ b) :
    let rows := (cards id α).run (cardHistory a b x y)
    rows a = some ⟨a, some x⟩ ∧ rows b = some ⟨b, some y⟩ := by
  simp [Smh.Machine.run, Smh.Machine.runFrom, cards, cardHistory, putAt, distinct, Ne.symm distinct]

theorem reused_card_rows (a b : CardOccurrence) (x y : α) (reuse : a.callId = b.callId)
    (distinct : a ≠ b) :
    let events := cardHistory a b x y
    visibleRows [a,b] CardOccurrence.callId ((cards CardOccurrence.callId α).run events) = [(a,y)] ∧
    visibleRows [a,b] id ((cards id α).run events) = [(a,x), (b,y)] := by
  obtain ⟨ha, hb⟩ := occurrence_preserves_both a b x y distinct
  have raw := raw_key_overwrites_first a b x y reuse
  simp [visibleRows, ← reuse, raw, ha, hb, distinct, guard]

theorem other_occurrences_preserve_row (k : CardOccurrence) (events : List (CardUpdate α))
    (others : ∀ e ∈ events, e.owner ≠ k) (slots : CardOccurrence → Option (CardSlot α)) :
    (cards id α).runFrom slots events k = slots k := by
  induction events generalizing slots with
  | nil => rfl
  | cons e rest ih =>
    rw [Smh.Machine.runFrom, List.foldl_cons, ← Smh.Machine.runFrom, ih (fun v h => others v (List.mem_cons_of_mem _ h))]
    have h := Ne.symm (others e List.mem_cons_self)
    cases e <;> simp_all [CardUpdate.owner, cards, putAt]

private theorem raw_slots_match (K : List CardOccurrence)
    (inj : ∀ a ∈ K, ∀ b ∈ K, a.callId = b.callId → a = b) :
    ∀ (events : List (CardUpdate α)) (raw : ToolCallId → Option (CardSlot α))
      (occ : CardOccurrence → Option (CardSlot α)),
      (∀ e ∈ events, e.owner ∈ K) → (∀ k ∈ K, raw k.callId = occ k) →
      ∀ k ∈ K, (cards CardOccurrence.callId α).runFrom raw events k.callId = (cards id α).runFrom occ events k := by
  intro events
  induction events with
  | nil => intro raw occ _ h k hk; exact h k hk
  | cons e rest ih =>
    intro raw occ owners h k hk
    simp only [Smh.Machine.runFrom, List.foldl_cons] at *
    apply ih _ _ (fun e' he' => owners e' (List.mem_cons_of_mem _ he'))
    · intro j hj
      have ha : e.owner ∈ K := owners e List.mem_cons_self
      by_cases same : j = e.owner
      · subst same
        cases e <;> simp_all [cards, putAt, CardUpdate.owner]
      · have differ : j.callId ≠ e.owner.callId := fun c => same (inj j hj _ ha c)
        cases e <;> simp_all [cards, putAt, CardUpdate.owner]
    · exact hk

/-- Regression frame for the card fix (#4): when no two declared occurrences share a call ID,
    keying cards by raw call ID and by occurrence produce the same rows for every query among them. -/
theorem raw_rows_match_occurrence (events : List (CardUpdate α)) (K queries : List CardOccurrence)
    (owners : ∀ e ∈ events, e.owner ∈ K) (inj : ∀ a ∈ K, ∀ b ∈ K, a.callId = b.callId → a = b)
    (asked : ∀ q ∈ queries, q ∈ K) :
    visibleRows queries CardOccurrence.callId ((cards CardOccurrence.callId α).run events) =
      visibleRows queries id ((cards id α).run events) := by
  have slots := raw_slots_match K inj events (fun _ => none) (fun _ => none) owners (fun _ _ => rfl)
  have e1 : (cards CardOccurrence.callId α).init = fun _ => none := rfl
  have e2 : (cards id α).init = fun _ => none := rfl
  simp only [visibleRows, Smh.Machine.run, e1, e2]
  induction queries with
  | nil => rfl
  | cons q rest ih =>
    have hq := slots q (asked q List.mem_cons_self)
    simp only [List.filterMap_cons, id] at hq ih ⊢
    rw [hq, ih (fun q' h => asked q' (List.mem_cons_of_mem _ h))]

end Model
