import Model.Recovery
import Model.Core

namespace Model

theorem original_loses_claim_on_retry :
    (promptJournal false).run [.submit, .claim, .restart, .submit] = .lost := rfl

/-- After acceptance, arbitrary retries, claims, durable admissions and
    restarts preserve a live copy or the committed user message. The alphabet
    ClaimRecoveryOp excludes the two durable halves of a steer (bug 8). -/
theorem repaired_preserves_prompt (suffix : List ClaimRecoveryOp) :
    let endPlace := (promptJournal true).run (.submit :: suffix)
    endPlace = .queued ∨ endPlace = .claimed ∨ endPlace = .recorded := by
  suffices h : ∀ (p : PromptLocation), (p = .queued ∨ p = .claimed ∨ p = .recorded) →
      let q := (promptJournal true).runFrom p suffix
      q = .queued ∨ q = .claimed ∨ q = .recorded from h .queued (Or.inl rfl)
  induction suffix with
  | nil => exact fun _ hp => hp
  | cons e _ ih =>
    intro p hp
    apply ih
    rcases hp with rfl | rfl | rfl <;> cases e <;> simp [promptJournal]

end Model
