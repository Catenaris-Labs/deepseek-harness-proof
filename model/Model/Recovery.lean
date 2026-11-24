import Model.Core

namespace Model

structure PromptIdentity where
  requestId : PromptRequestId
  messageId : MessageId
  deriving DecidableEq, Lean.FromJson, Lean.ToJson

/-- A single request in its durable deduplication index, queue, outstanding
    claim or user history. The tracked prompt retains both original IDs. -/
inductive PromptLocation | unseen | queued | claimed | recorded | lost | steering
  deriving DecidableEq

inductive ClaimRecoveryOp | submit | claim | recordUser | restart
  deriving Lean.FromJson

def promptJournal (restore : Bool) : Smh.Machine PromptLocation ClaimRecoveryOp where
  init := .unseen
  step place op := match op, place with
    | .submit, .unseen => .queued
    | .claim, .queued => .claimed
    | .recordUser, .claimed => .recorded
    | .restart, .claimed => if restore then .queued else .lost
    | .restart, .steering => .lost
    | _, other => other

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
