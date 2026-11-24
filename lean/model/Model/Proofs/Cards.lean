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

end Model
