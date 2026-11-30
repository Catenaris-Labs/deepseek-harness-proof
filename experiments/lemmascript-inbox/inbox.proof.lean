import «inbox.def»

namespace InboxRecovery

/-- For a splice that really removed a message, the recovery reader registers
    a claim exactly for a non-discarding removal with no replacement entries. -/
theorem registers_iff (discard : Bool) (count : Int) (added : Array String)
    (removed : 0 < count) :
    Pure.recordsClaim (Pure.journalOutcome discard count) added = true ↔
      discard = false ∧ added.size = 0 := by
  cases discard <;> simp [Pure.recordsClaim, Pure.journalOutcome, removed]

/-- Compose the generated Velvet methods, including their return effects. -/
theorem journal_then_recovery {α : Type} (messageId : α → String) (discard : Bool)
    (count : Int) (added : Array α) (removed : 0 < count) :
    (journalOutcome discard count >>= fun outcome => recordsClaim outcome (added.map messageId)) =
      pure (decide (discard = false ∧ added.size = 0)) := by
  have result : Pure.recordsClaim (Pure.journalOutcome discard count) (added.map messageId) =
      decide (discard = false ∧ added.size = 0) := by
    apply Bool.eq_iff_iff.mpr
    simpa using registers_iff discard count (added.map messageId) removed
  rw [← result]
  rfl

end InboxRecovery

#print axioms InboxRecovery.registers_iff
#print axioms InboxRecovery.journal_then_recovery
