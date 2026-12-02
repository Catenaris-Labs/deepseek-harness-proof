import Unit14.Proofs
import Model.Proofs.SteerRecovery

/-! The rules of `spec/turns/unit14-queue-claim.md` as theorems about the model.

The live queue is `mutate`, `claim` and `step`; the boundaries are `takeWaiting` and
`simulateClaims`. On the live queue the original `2e39e70` and the fork `254a15c` agree;
the unit's comparisons show no difference and no judge rejection on either. Issue 8 is a
cold-recovery failure of a steer cut between its removal and its insertion: it breaks the
recovery rule of unit 21 (an accepted input stays pending work until its `user/message`),
and `Model.SteerRecovery` states it for the original's two-record move and the fork's
atomic move. -/

open Lean

namespace Unit14.Spec

/-- Q1: once claimed, an edit, removal or steer changes nothing and is reported as not
found; later actions never claim it again. -/
theorem q1_sealed (item : Item) (action : Mutation) (sealed : item.place = .claimed) :
    mutate item action = (item, false) := claim_seals_against_stale_action item action sealed

theorem q1_once (ops : List QueueAction) : (ops.foldl step ({} : Item)).claims ≤ 1 :=
  any_interleaving_claims_at_most_once ops

/-- Q2: an edit keeps the item's place, and a turn boundary takes the edited text once. -/
theorem q2_edit (item : Item) :
    (mutate item .edit).1.place = item.place ∧ claim (mutate ({} : Item) .edit).1 .turn = ⟨.claimed, true, 1⟩ :=
  ⟨edit_preserves_queue_membership item, edit_then_turn_claims_edited_item_once⟩

/-- Q3: a removed item is never claimed, by any later actions. -/
theorem q3_removed (item : Item) (h : pending item = true) (boundary : Boundary) (ops : List QueueAction) :
    claim (mutate item .remove).1 boundary = (mutate item .remove).1 ∧
      ops.foldl step (mutate item .remove).1 = (mutate item .remove).1 := by
  refine ⟨removed_item_cannot_be_claimed item h boundary, removed_item_stays_removed ops _ ?_⟩
  simp [mutate, h]

/-- Q4: a steer moves a next-turn item to next-step; the next step boundary takes it once,
and an ordinary step boundary does not take an unsteered item. -/
theorem q4_steer (item : Item) (whereQueued : item.place = .nextTurn) :
    (mutate item .steer).1.place = .nextStep ∧ (claim (mutate item .steer).1 .step).place = .claimed ∧
      claim item .step = item :=
  ⟨(steer_moves_to_next_step item whereQueued).1, (steer_moves_to_next_step item whereQueued).2,
    step_does_not_claim_unsteered_input item whereQueued⟩

theorem q4_once : claim (mutate ({} : Item) .steer).1 .step = ⟨.claimed, false, 1⟩ :=
  steer_then_step_claims_original_once

/-- Issue 8 on the original: a steer whose removal is durable and whose insertion is not
leaves the accepted prompt lost after a restart, and a retry of its request changes
nothing. The fork writes the move atomically, so a restart finds it in one queue. -/
theorem q4_torn_original (p retry : Model.PromptIdentity) (same : retry.requestId = p.requestId) :
    (Model.SteerRecovery.cold false p .removed).prompts = [⟨p, false, .lost⟩] ∧
      Model.sessionStep (Model.SteerRecovery.cold false p .removed) (.submit retry false) =
        Model.SteerRecovery.cold false p .removed :=
  Model.SteerRecovery.removed_loses_prompt_on_retry false p retry same

theorem q4_atomic_fixed (p : Model.PromptIdentity) (complete : Bool) :
    let initial := Model.sessionStep {} (.submit p false)
    ((Model.recoveryMachine true).step (Model.SteerRecovery.applyMoveRecord p complete initial) .restart).prompts =
      [⟨p, complete, .queued⟩] :=
  Model.SteerRecovery.atomic_move_survives_restart p true complete

/-- Q5: the boundaries keep every waiting message, in FIFO order. -/
theorem q5_fifo (s q : List String) (ops : List Bool) (xs : List String) (first : Nat) :
    (simulateClaims s q ops).1.flatten ++ ((simulateClaims s q ops).2.1 ++ (simulateClaims s q ops).2.2) = s ++ q ∧
      (drainOrdinary first xs).map Occurrence.text = xs :=
  ⟨claims_conserve_order s q ops, draining_preserves_fifo xs first⟩

end Unit14.Spec
