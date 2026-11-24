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

end Model
