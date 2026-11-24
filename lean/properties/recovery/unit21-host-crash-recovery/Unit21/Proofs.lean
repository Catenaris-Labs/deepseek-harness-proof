import Unit21.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit21

theorem recorded_without_result_remains_unknown : outcome .recorded = .unknown := by rfl

theorem proposed_without_record_is_not_started : outcome .requested = .notStarted := by rfl

theorem recovery_keeps_durable_result (value : String) : outcome (.result value) = .saved value := by rfl

theorem recovery_keeps_calls_and_users (turn : DurableTurn) :
    (closeInterrupted turn).calls = turn.calls ∧ (closeInterrupted turn).users = turn.users := by
  by_cases h : turn.ending = .openTurn <;> simp [closeInterrupted, h]

theorem recovery_has_no_tool_side_effect (turn : DurableTurn) :
    (closeInterrupted turn).effects = turn.effects := by
  by_cases h : turn.ending = .openTurn <;> simp [closeInterrupted, h]

theorem crash_closes_open_turn_and_step (turn : DurableTurn) (openEnd : turn.ending = .openTurn) :
    (closeInterrupted turn).ending = .interrupted ∧ (closeInterrupted turn).openStep = false := by
  simp [closeInterrupted, openEnd]

theorem recovery_does_not_modify_completed_turn (turn : DurableTurn) (closed : turn.ending = .completed) :
    closeInterrupted turn = turn := by simp [closeInterrupted, closed]

theorem repeating_recovery_is_idempotent (turn : DurableTurn) :
    closeInterrupted (closeInterrupted turn) = closeInterrupted turn := by
  by_cases h : turn.ending = .openTurn <;> simp [closeInterrupted, h]

theorem repair_never_fabricates_a_successful_tool_result (turn : DurableTurn)
    (openEnd : turn.ending = .openTurn) (id : Model.ToolCallId) (value : String) :
    (id, RecoveredResult.saved value) ∉ (closeInterrupted turn).repairs := by
  simp only [closeInterrupted, openEnd, ite_true, List.mem_filterMap]
  rintro ⟨⟨key, state⟩, _, repair⟩
  cases state <;> simp [outcome] at repair

theorem same_durable_call_has_same_unknown_result_before_and_after_effect
    (first second : DurableTurn) (sameEnd : first.ending = second.ending) (sameCalls : first.calls = second.calls) :
    (closeInterrupted first).repairs = (closeInterrupted second).repairs ∨ first.ending ≠ .openTurn := by
  by_cases h : first.ending = .openTurn
  · simp [closeInterrupted, h, ← sameEnd, sameCalls]
  · exact Or.inr h

theorem unclaimed_input_stays_queued : restoreAdmission .queued = .queued := by rfl

theorem claim_without_durable_admission_remains_recoverable :
    restoreAdmission .claimed = .queued := by rfl

theorem admitted_input_is_not_requeued : restoreAdmission .admitted = .admitted := by rfl

theorem claim_and_admission_are_idempotent (s : InboxView) :
    inboxStep (inboxStep s .claimed) .claimed = inboxStep s .claimed ∧
    inboxStep (inboxStep s .userMessage) .userMessage = inboxStep s .userMessage := by
  cases hq : s.queued <;> cases hc : s.unconsumed <;> simp [inboxStep, hq, hc]

theorem claimed_prompt_after_crash (msg : Prompt) :
    let claimed := [.inserted msg, .claimed].foldl inboxStep {}
    let original := recoverInbox false claimed
    let repaired := recoverInbox true claimed
    original.queued = none ∧ original.user = none ∧ retryEvents original msg = [] ∧
    repaired.queued = some msg ∧ retryEvents repaired msg = [] ∧
    ([.claimed, .userMessage].foldl inboxStep repaired).user = some msg := by simp [recoverInbox, inboxStep, retryEvents]

theorem repeated_inbox_recovery_is_stable (s : InboxView) (restore : Bool) :
    recoverInbox restore (recoverInbox restore s) = recoverInbox restore s := by
  cases restore <;> cases h : s.unconsumed <;> simp [recoverInbox, inboxStep, h]

theorem finished_claim_is_never_requeued (msg : Prompt) :
    (recoverInbox true ([.inserted msg, .claimed, .userMessage].foldl inboxStep {})).queued = none ∧
    (recoverInbox true ([.inserted msg, .claimed, .cancelled].foldl inboxStep {})).queued = none := by
  exact ⟨rfl, rfl⟩

/-- With no new arrivals, the first boundary drains the steered queue.
    Exactly one ordinary message can be consumed per turn, in queue order. -/
theorem recovered_targets_keep_their_delivery_boundary (q : RestoredQueues) (ops : List Bool) :
    let (batches, left) := claimSchedule q ops
    batches.flatten = (if ops.isEmpty then [] else q.step) ++ q.turn.take (ops.count true) ∧
      left.step = (if ops.isEmpty then q.step else []) ∧ left.turn = q.turn.drop (ops.count true) := by
  induction ops generalizing q with
  | nil => simp [claimSchedule]
  | cons atTurn rest ih =>
    obtain ⟨step, turn⟩ := q
    cases atTurn
    · obtain ⟨batches, remainingStep, remainingTurn⟩ := ih ⟨[], turn⟩
      simp_all [claimSchedule, takeRestored]
    · cases turn with
      | nil =>
        obtain ⟨batches, remainingStep, remainingTurn⟩ := ih ⟨[], []⟩
        simp_all [claimSchedule, takeRestored]
      | cons first tail =>
        obtain ⟨batches, remainingStep, remainingTurn⟩ := ih ⟨[], tail⟩
        simp_all [claimSchedule, takeRestored, List.append_assoc]

theorem restored_queues_preserve_pending_order (steps turns : List (Prompt × Bool)) (queued : RestoredQueues) :
    let restored := restoreTargets (steps.map claimedView) (turns.map claimedView) queued
    let pending := fun (xs : List (Prompt × Bool)) => (xs.filter fun e => !e.2).map Prod.fst
    restored.step = pending steps ++ queued.step ∧ restored.turn = pending turns ++ queued.turn := by
  have order (xs : List (Prompt × Bool)) :
      (xs.map claimedView).filterMap (fun c => (recoverInbox true c).queued) =
        (xs.filter fun e => !e.2).map Prod.fst := by
    induction xs with
    | nil => rfl
    | cons entry rest ih =>
      obtain ⟨msg, admitted⟩ := entry
      cases admitted <;> simp [claimedView, recoverInbox, inboxStep, ← ih]
  exact ⟨congrArg (· ++ queued.step) (order steps), congrArg (· ++ queued.turn) (order turns)⟩

/-- A restored inbox retains the same step/turn claim rule as the live queue. -/
def sharedRefinement (q : RestoredQueues) : Smh.FnRefinement
    (fun b => Model.claimInbox b q.step q.turn) (takeRestored q) where
  input := id
  output := fun p => (p.1, ⟨[], p.2⟩)
  agrees := by
    intro x
    cases x <;> rfl

/-- Cold-restored queues preserve step/turn ownership across any claim sequence. -/
def claimsRefinement (initial : RestoredQueues) : Smh.Refinement
    (Model.inboxClaims initial.step initial.turn)
    (Smh.Machine.mk initial (fun q atTurn => (takeRestored q atTurn).2)) where
  state := fun q => ⟨q.1, q.2⟩
  event := some
  init := rfl
  step := by intro q b; cases b <;> rfl

def systemRefinement (q : RestoredQueues) : Smh.Refinement
    (Model.system (Model.initialSystem q.step q.turn))
    (Smh.Machine.mk q (fun s b => (takeRestored s b).2)) :=
  (Model.queueProjection q.step q.turn).trans (claimsRefinement q)

def journalRefinement (restore : Bool) (msg : Prompt) : Smh.Refinement
    (Model.promptJournal restore) (requestMachine restore msg) where
  state := promptView msg
  event := some
  init := rfl
  step p op := by cases restore <;> cases p <;> cases op <;> rfl

theorem original_retry_keeps_lost_view (msg : Prompt) :
    let lost := (requestMachine false msg).run [.submit, .claim, .restart, .submit]
    lost.seen = true ∧ lost.queued = none ∧ lost.unconsumed = none ∧ lost.user = none := by
  have eqn := (journalRefinement false msg).run [.submit, .claim, .restart, .submit]
  change promptView msg ((Model.promptJournal false).run [.submit, .claim, .restart, .submit]) =
    (requestMachine false msg).run [.submit, .claim, .restart, .submit] at eqn
  rw [← eqn, Model.original_loses_claim_on_retry]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem accepted_prompt_survives_any_suffix (msg : Prompt) (ops : List Model.ClaimRecoveryOp) :
    let view := (requestMachine true msg).run (.submit :: ops)
    view.queued = some msg ∨ view.unconsumed = some msg ∨ view.user = some msg := by
  have eqn := (journalRefinement true msg).run (.submit :: ops)
  change promptView msg _ = (requestMachine true msg).run ((Model.ClaimRecoveryOp.submit :: ops).filterMap some) at eqn
  simp only [List.filterMap_some] at eqn
  rw [← eqn]
  rcases Model.repaired_preserves_prompt ops with h | h | h <;> simp [h, promptView]

def routedRestoredQueues (scope : Model.JournalScope) (initial : {h // scope.ready h}) :
    Smh.Refinement (Model.scopedHost scope initial)
      (Smh.Machine.mk (RestoredQueues.mk (scope.view initial.val).waiting.1 (scope.view initial.val).waiting.2)
        (fun q b => (takeRestored q b).2)) :=
  (Model.journalQueues scope initial).trans (claimsRefinement ⟨(scope.view initial.val).waiting.1,(scope.view initial.val).waiting.2⟩)

theorem restoredAtMixed  :
    Model.promptsSlice.Tracks (fun s => RestoredQueues.mk (Model.queuedAt s.prompts true) (Model.queuedAt s.prompts false)) :=
  Model.promptsSlice.tracks _ (fun _ => rfl)

def claimInputs : Smh.Refinement (Model.sessionProtocol {} Model.SessionOp.claim)
    (Smh.Machine.mk (RestoredQueues.mk [] []) (fun q atTurn => (takeRestored q atTurn).2)) := Model.claimInputs.trans (claimsRefinement ⟨[],[]⟩)

theorem claimInputsMixed  :
    Model.promptsSlice.Tracks (claimInputs.state) :=
  Model.promptsSlice.tracks _ (fun _ => rfl)

def claimExecution (sid : Model.SessionId) : Smh.Refinement Model.hostJournal
    (Model.protocolExecution Model.promptsSlice claimInputs Model.claimDecoder) :=
  (Model.journalProjection sid).trans (Model.protocolExecutionProjection Model.promptsSlice claimInputs
    (Model.promptsSlice.tracks _ (fun _ => rfl)) Model.claimDecoder)

theorem claimsRefinementInHost (initial : RestoredQueues) :
    Model.HostSubstitution (claimsRefinement initial) :=
  Model.substituteInHost _

theorem systemRefinementInHost (q : RestoredQueues) :
    Model.HostSubstitution (systemRefinement q) :=
  Model.substituteInHost _

theorem journalRefinementInHost (restore : Bool) (msg : Prompt) :
    Model.HostSubstitution (journalRefinement restore msg) :=
  Model.substituteInHost _

theorem claimInputsInHost (sid : Model.SessionId) :
    Model.HostReplayLaw (claimExecution sid) :=
  Model.replayInHost _

end Unit21
