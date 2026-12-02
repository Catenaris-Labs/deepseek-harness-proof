import Unit21.Proofs

/-! The rules of `spec/recovery/unit21-host-crash-recovery.md` as theorems about the model.

Tool and Turn repair is `closeInterrupted`; inbox recovery is `recoverInbox restore`, with
`restore := false` for the original `2e39e70` and `true` for the fork `254a15c` (the
`fixed` variant). Where the original breaks a rule the theorem is its negation with the
counterexample, a claimed prompt whose `user/message` is not on disk, which the Web case
`claimed` and the component comparisons reproduce on the real Host. -/

open Lean

namespace Unit21.Spec

/-- R1: a queued prompt stays queued; a retry of its request appends nothing. -/
theorem r1_queued (restore : Bool) (msg : Prompt) :
    (recoverInbox restore ([.inserted msg].foldl inboxStep {})).queued = some msg ∧
      retryEvents (recoverInbox restore ([.inserted msg].foldl inboxStep {})) msg = [] := by
  cases restore <;> simp [recoverInbox, inboxStep, retryEvents]

/-- R2: a claimed prompt without its `user/message` is queued again with its identity; a
retry of its request appends nothing. -/
def R2 (restore : Bool) : Prop :=
  ∀ msg : Prompt, (recoverInbox restore (claimedView (msg, false))).queued = some msg ∧
    retryEvents (recoverInbox restore (claimedView (msg, false))) msg = []

theorem r2_fixed : R2 true := by
  intro msg; simp [recoverInbox, claimedView, inboxStep, retryEvents]

/-- R2 fails on the original (issue 2): the claim is dropped at the crash boundary, and a
retry is answered from the old admission while nothing is queued. -/
theorem r2_original_fails : ¬ R2 false := by
  intro h
  have := (h ⟨⟨"rpc"⟩, ⟨"message"⟩⟩).1
  simp [recoverInbox, claimedView, inboxStep] at this

theorem r2_original_lost (msg : Prompt) :
    (recoverInbox false (claimedView (msg, false))).queued = none ∧
      retryEvents (recoverInbox false (claimedView (msg, false))) msg = [] := by
  simp [recoverInbox, claimedView, inboxStep, retryEvents]

/-- R3: a prompt whose `user/message` is on disk is neither queued again nor re-admitted. -/
theorem r3_admitted (restore : Bool) (msg : Prompt) :
    (recoverInbox restore (claimedView (msg, true))).queued = none ∧
      (recoverInbox restore (claimedView (msg, true))).user = some msg ∧
      retryEvents (recoverInbox restore (claimedView (msg, true))) msg = [] := by
  cases restore <;> simp [recoverInbox, claimedView, inboxStep, retryEvents]

/-- R4–R6: a proposed call is closed as not started, a recorded one as unknown, a saved
result is kept; repair never fabricates a success and runs no tool. -/
theorem r4_r6_outcomes (value : String) :
    outcome .requested = .notStarted ∧ outcome .recorded = .unknown ∧ outcome (.result value) = .saved value :=
  ⟨rfl, rfl, rfl⟩

theorem r4_r6_no_effect (turn : DurableTurn) : (closeInterrupted turn).effects = turn.effects :=
  recovery_has_no_tool_side_effect turn

theorem r4_r6_no_success (turn : DurableTurn) (openEnd : turn.ending = .openTurn) (id : Model.ToolCallId) (v : String) :
    (id, RecoveredResult.saved v) ∉ (closeInterrupted turn).repairs :=
  repair_never_fabricates_a_successful_tool_result turn openEnd id v

/-- R7: an open Turn ends `interrupted` with its step closed; a completed Turn is left. -/
theorem r7_turn (turn : DurableTurn) :
    (turn.ending = .openTurn → (closeInterrupted turn).ending = .interrupted ∧ (closeInterrupted turn).openStep = false) ∧
      (turn.ending = .completed → closeInterrupted turn = turn) :=
  ⟨crash_closes_open_turn_and_step turn, recovery_does_not_modify_completed_turn turn⟩

/-- R8: recovery keeps the prefix and is idempotent. -/
theorem r8_prefix_idempotent (turn : DurableTurn) (s : InboxView) (restore : Bool) :
    (closeInterrupted turn).calls = turn.calls ∧ (closeInterrupted turn).users = turn.users ∧
      closeInterrupted (closeInterrupted turn) = closeInterrupted turn ∧
      recoverInbox restore (recoverInbox restore s) = recoverInbox restore s :=
  ⟨(recovery_keeps_calls_and_users turn).1, (recovery_keeps_calls_and_users turn).2,
    repeating_recovery_is_idempotent turn, repeated_inbox_recovery_is_stable s restore⟩

/-- The restored targets: the fork puts an unconsumed claim back ahead of what is still
queued; the original's queues hold only what was never claimed. -/
def Targets (restore : Bool) : Prop :=
  ∀ msg : Prompt, (restoreTargets [claimedView (msg, false)] [] ⟨[], []⟩ restore).step = [msg]

theorem targets_fixed : Targets true := by
  intro msg; simp [restoreTargets, recoverInbox, claimedView, inboxStep]

theorem targets_original_fails : ¬ Targets false := by
  intro h
  have := h ⟨⟨"rpc"⟩, ⟨"message"⟩⟩
  simp [restoreTargets, recoverInbox, claimedView, inboxStep] at this

end Unit21.Spec
