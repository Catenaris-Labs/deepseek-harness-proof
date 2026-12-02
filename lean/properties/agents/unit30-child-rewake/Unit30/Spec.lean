import Unit30.Proofs
import Unit30.Observe

/-! The rules of `spec/agents/unit30-child-rewake.md` as theorems about the model.

The wake schedule is `wakeEvent` over `phases`; parent notices are `predict`. The Web cards
are `shownCards false` for the original `2e39e70` (one Context per call ID,
`originalMerge`) and `shownCards true` for the fork `254a15c` (the `fixed` variant). Where
the original breaks a rule the theorem is its negation with the reused-ID schedule, which
`child-rewake.e2e.ts` reproduces on the real Host and Chrome. -/

open Lean

namespace Unit30.Spec

/-- W1: a body stopped before it returns leaves its run aborted, and a late return from an
older Turn changes neither the new run nor its parent notice. -/
theorem w1_stopped (k : TurnCallKey) (v : String) : finish ⟨k, .stopping⟩ k v = ⟨k, .aborted⟩ :=
  stopped_body_discards_value k v

theorem w1_stale (s : ChildRun) (old : TurnCallKey) (v : String) (h : old.turn ≠ s.key.turn) :
    finish s old v = s ∧ publish (finish s old v) = publish s :=
  ⟨stale_return_preserves_new_slot s old v h, stale_return_cannot_change_notice s old v h⟩

/-- W2: no new call while the old body is outstanding; after the abort the wake opens a
later Turn, reusing the call ID. -/
theorem w2_wake (k : TurnCallKey) (t : Nat) (h : k.turn < t) :
    wake ⟨k, .stopping⟩ t k.callId = none ∧ wake ⟨k, .aborted⟩ t k.callId = some ⟨{k with turn := t}, .running⟩ :=
  ⟨outstanding_body_blocks_new_call k t, wake_reuses_id_in_fresh_turn k t h⟩

/-- W3: one notice per settled activation: draining gives one completed notice with the new
value; settled gives aborted without values, then completed with the new value. -/
theorem w3_notices (reuse : Bool) :
    predict ⟨.draining, reuse⟩ = [⟨⟨"child"⟩, "completed", ["NEW_GOOD_VALUE"]⟩] ∧
      predict ⟨.settled, reuse⟩ = [⟨⟨"child"⟩, "aborted", []⟩, ⟨⟨"child"⟩, "completed", ["NEW_GOOD_VALUE"]⟩] := by
  cases reuse <;> decide

/-- W4: one card per Turn's call, the old Turn's a cancelled error, the new Turn's ok with
only the new value. -/
def W4 (fresh : String) (cards : List Shown) : Prop :=
  cards.map (fun c => (c.turn, c.id, c.state, c.cancelled, c.values)) =
    [(1, oldId, "error", true, []), (2, fresh, "ok", false, ["NEW_GOOD_VALUE"])]

instance (fresh : String) (cards : List Shown) : Decidable (W4 fresh cards) := by unfold W4; infer_instance

theorem w4_fixed (reuse : Bool) : W4 (newId reuse) (shownCards true (newId reuse)) := by
  cases reuse <;> decide

/-- With distinct call IDs the original keeps both cards. -/
theorem w4_original_distinct : W4 (newId false) (shownCards false (newId false)) := by decide

/-- W4 fails on the original when the wake reuses the call ID (issue 4): one card, at the old
Turn, showing the new result and not cancelled. -/
theorem w4_original_fails : ¬ W4 (newId true) (shownCards false (newId true)) := by decide

theorem w4_original_card : (shownCards false (newId true)).map (fun c => (c.turn, c.id, c.state, c.cancelled, c.values)) =
    [(1, "unit30-reused", "ok", false, ["NEW_GOOD_VALUE"])] := by decide

end Unit30.Spec
