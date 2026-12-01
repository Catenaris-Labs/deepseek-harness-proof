import «CloserProgram.types»
import Unit21
import Unit23
import PromptBridge

namespace DshClosers
open Unit23

/-- Project the Set in openTurnClosers onto one request in the current open turn.
    Events outside this turn are discarded when the real scanner clears the Set. -/
def visit (id : Model.ApprovalId) (prior : Bool) : AuditEvent → Bool
  | .asked q => Pure.pendingAsk prior "approval/asked" true (decide (q = id))
  | .decided q _ => Pure.pendingAsk prior "approval/decided" true (decide (q = id))

private theorem scan_pending (id : Model.ApprovalId) (log : List AuditEvent) (prior : Bool)
    (missing : decisionFor id log = []) :
    log.foldl (visit id) prior = (prior || asked id log) := by
  induction log generalizing prior with
  | nil => simp [asked]
  | cons ev rest ih =>
    cases ev with
    | asked q =>
      have tail : decisionFor id rest = [] := missing
      rw [List.foldl_cons, ih _ tail]
      by_cases h : q = id
      · simp [visit, Pure.pendingAsk, asked, h]
      · simp [visit, Pure.pendingAsk, asked, h, beq_false_of_ne h]
    | decided q outcome =>
      by_cases h : q = id
      · simp [decisionFor, h] at missing
      · have tail : decisionFor id rest = [] := by simpa [decisionFor, h] using missing
        rw [List.foldl_cons, ih _ tail]
        simp [visit, Pure.pendingAsk, asked, h]

def decisions (fixed : Bool) (id : Model.ApprovalId) (log : List AuditEvent) :=
  let emits := if fixed then Pure.fixedCancels true "interrupted" else Pure.oldCancels
  decisionFor id log ++
    (if emits && log.foldl (visit id) false then [.decided .cancelled] else [])

theorem pending_closed (log : List AuditEvent) (id : Model.ApprovalId)
    (present : AuditEvent.asked id ∈ log) (pending : decisionFor id log = []) :
    decisions false id log = [] ∧ decisions true id log = [.decided .cancelled] := by
  have h := restart_resolves_each_pending_ask log id present pending
  have seen : asked id log = true := List.any_eq_true.mpr ⟨_, present, by simp⟩
  have fixed : decisions true id log = decisionFor id (restartAudit true log) := by
    rw [h.2]
    simp [decisions, Pure.fixedCancels, scan_pending _ _ _ pending, seen, pending]
  have old : decisions false id log = decisionFor id (restartAudit false log) := by
    simp [decisions, Pure.oldCancels, restartAudit]
  rw [fixed, old]
  exact h

/-- One tracked approval, with the Set membership encoded by absent status.
    This observation assumes the same id is not reissued after its decision. -/
def closeSlot (a : HostApproval) : HostApproval :=
  if Pure.fixedCancels true "interrupted" && a.status.isNone then
    {a with status := some (.decided .cancelled)} else a

private theorem slot_agrees (a : HostApproval) : closeSlot a = close a := by
  cases a with
  | mk host stream id status => cases status <;> rfl

theorem twice (a : HostApproval) : closeSlot (closeSlot a) = closeSlot a := by
  simp only [slot_agrees]
  exact recovery_is_idempotent a

end DshClosers

namespace DshClosers
open Model DshRecovery DshRecovery.PromptBridge

/-- Project a cold restart onto one durable approval record. In the original
    revision neither the closer nor ToolCallRecovery.results emits a decision. -/
def originalApproval (s : SessionState) (q : ApprovalId) :=
  if Pure.oldCancels then (s.asks q).map closeApproval else s.asks q

private theorem originalApproval_agrees (s : SessionState) (q : ApprovalId) :
    originalApproval s q = ((recoveryMachine false).step s .restart).asks q := by rfl

theorem original_approval (s : SessionState) (q : ApprovalId) :
    originalApproval s q = s.asks q := by
  rw [originalApproval_agrees]
  exact original_leaves_ask_open s q

theorem original_pending (s : SessionState) (q : ApprovalId) (k : CardOccurrence)
    (pending : s.asks q = some ⟨k, none⟩) : originalApproval s q = some ⟨k,none⟩ := by
  rw [originalApproval_agrees]
  exact Liveness.original_restart_leaves_approval_pending s q k pending

/-- Receipt and admission observations use the same single-request driver as
    PromptBridge. The two versions select recovery rows from different closers. -/
theorem original_retry (m : Message) :
    [ClaimRecoveryOp.submit, .claim, .restart, .submit].foldlM
      (advanceWith Pure.oldRestores m) {} = some {seen := true} := by
  have agree := replayWith Pure.oldRestores m .unseen (by simp [allowed]) [.submit, .claim, .restart, .submit]
  change _ = some (embed m ((promptJournal false).run [.submit, .claim, .restart, .submit])) at agree
  rw [original_loses_claim_on_retry] at agree
  exact agree

theorem original_suffix (m : Message) (suffix : List ClaimRecoveryOp) :
    ([ClaimRecoveryOp.submit, .claim, .restart] ++ suffix).foldlM
      (advanceWith Pure.oldRestores m) {} = some {seen := true} := by
  have agree := replayWith Pure.oldRestores m .unseen (by simp [allowed]) ([.submit, .claim, .restart] ++ suffix)
  have h := Liveness.original_claim_never_delivered suffix
  change (promptJournal false).runFrom .unseen ([.submit, .claim, .restart] ++ suffix) = .lost at h
  change _ = some (embed m ((promptJournal false).runFrom .unseen _)) at agree
  rw [h] at agree
  exact agree

theorem fixed_policy : Pure.fixedRestores true "interrupted" = true := rfl
end DshClosers

namespace DshClosers
open DshRecovery DshRecovery.PromptBridge Model

/-- Observe the six fields of the registered single-request crash scenario.
    The message was inserted locally, with a user RPC identity. Read the
    receipt from that insertion, independently of whether recovery requeues it. -/
def crashFields (m : Message) : Option (Bool × Bool × Bool × Bool × Bool × Bool) := do
  let ops := [ClaimRecoveryOp.submit, .claim, .restart]
  let old ← ops.foldlM (advanceWith Pure.oldRestores m) {}
  let fixed ← ops.foldlM (advanceWith (Pure.fixedRestores true "interrupted") m) {}
  let after ← [ClaimRecoveryOp.claim, .recordUser].foldlM (advance m) fixed
  let receipt := Pure.receiptKind "user" true
  return (old.inbox.turn.isEmpty, !old.recorded, !Pure.retryEnqueues (receipt && old.seen),
    fixed.inbox.turn.head?.map Message.id == some m.id, !Pure.retryEnqueues (receipt && fixed.seen), after.recorded)

private def modelFields (p : Unit21.Prompt) :=
  let claimed := [Unit21.InboxEvent.inserted p, .claimed].foldl Unit21.inboxStep {}
  let old := Unit21.recoverInbox false claimed
  let fixed := Unit21.recoverInbox true claimed
  (old.queued.isNone, old.user.isNone, (Unit21.retryEvents old p).isEmpty,
    fixed.queued == some p, (Unit21.retryEvents fixed p).isEmpty,
    ([.claimed, .userMessage].foldl Unit21.inboxStep fixed).user == some p)

theorem claimed_after_restart (p : Unit21.Prompt) (data : Lean.Json) :
    crashFields ⟨p.messageId.raw, data⟩ = some (true,true,true,true,true,true) := by
  have eqn : crashFields ⟨p.messageId.raw,data⟩ = some (modelFields p) := by
    simp [crashFields, modelFields, Unit21.recoverInbox, Unit21.inboxStep, Unit21.retryEvents,
      advance, advanceWith, Pure.receiptKind, Pure.retryEnqueues, Pure.oldRestores, Pure.fixedRestores,
      step, Pure.eventOps, Pure.journalOutcome, Pure.recordsClaim, Pure.targetOrder, exec, splice,
      finish, putClaim, eraseClaim, List.foldlM, PromptBridge.enqueue, PromptBridge.restoreEvent]
  rw [eqn]
  obtain ⟨a,b,c,d,e,f⟩ := Unit21.claimed_prompt_after_crash p
  unfold modelFields
  simp only [a,b,c,d,e,f]
  simp

end DshClosers

namespace DshClosers

/-- Observe event tags but retain every original payload. For a nonempty
    repair the actual function can append any preceding synthetic records;
    the last push carries terminalTag. -/
def appendRepair (tag : α → String) (last : α) (synthetic : List α → List α) (log : List α) :=
  let active := log.foldl (fun p e => Pure.turnCursor p (tag e)) false
  if Pure.skipClosers active (!log.isEmpty) then log else log ++ (synthetic log ++ [last])

theorem raw_log_idempotent (tag : α → String) (last : α) (ends : tag last = Pure.terminalTag)
    (synthetic again : List α → List α) (log : List α) :
    appendRepair tag last again (appendRepair tag last synthetic log) = appendRepair tag last synthetic log := by
  unfold appendRepair
  dsimp only
  split
  · rfl
  · simp [List.foldl_append, ends, Pure.terminalTag, Pure.turnCursor, Pure.skipClosers]

/-- The pending Map supplies outstanding calls in insertion order. Already
    settled calls are absent. Preserve users/effects; only the journal is closed. -/
private def rowFor (c : Model.ToolCallId × Unit21.CallState) :
    Option (Model.ToolCallId × Unit21.RecoveredResult) := do
  let started ← match c.2 with
    | .requested => some false
    | .recorded => some true
    | .result _ => none
  return (c.1, if Pure.repairCode started = "TOOL_OUTCOME_UNKNOWN" then .unknown else .notStarted)

def closeSummary (t : Unit21.DurableTurn) :=
  if Pure.skipClosers (decide (t.ending = .openTurn)) true then t
  else {t with ending := .interrupted, openStep := false, repairs := t.calls.filterMap rowFor}

private theorem summary_agrees (t : Unit21.DurableTurn) : closeSummary t = Unit21.closeInterrupted t := by
  have rows : t.calls.filterMap rowFor = t.calls.filterMap (fun (id, call) =>
      match call with
      | .result _ => none
      | pending => some (id, Unit21.outcome pending)) := by
    apply congrArg (fun f => t.calls.filterMap f)
    funext c
    obtain ⟨id, state⟩ := c
    cases state <;> rfl
  by_cases h : t.ending = .openTurn <;> simp [closeSummary, Pure.skipClosers, Unit21.closeInterrupted, h, rows]
  congr 1

theorem restart_idempotent (turn : Unit21.DurableTurn) :
    closeSummary (closeSummary turn) = closeSummary turn := by
  simp only [summary_agrees]
  exact Unit21.repeating_recovery_is_idempotent turn

end DshClosers
