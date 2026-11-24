import Unit14.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit14

theorem claim_seals_against_stale_action (item : Item) (action : Mutation)
    (sealed : item.place = .claimed) : mutate item action = (item, false) := by
  cases action <;> simp [mutate, pending, sealed]

theorem edit_preserves_queue_membership (item : Item) :
    (mutate item .edit).1.place = item.place := by
  by_cases h : pending item = true <;> simp [mutate, h]

theorem removed_item_cannot_be_claimed (item : Item) (h : pending item = true)
    (boundary : Boundary) :
    claim (mutate item .remove).1 boundary = (mutate item .remove).1 := by
  simp [claim, mutate, h]

theorem step_does_not_claim_unsteered_input (item : Item)
    (whereQueued : item.place = .nextTurn) : claim item .step = item := by
  simp [claim, whereQueued]

theorem steer_moves_to_next_step (item : Item) (whereQueued : item.place = .nextTurn) :
    (mutate item .steer).1.place = .nextStep ∧
    (claim (mutate item .steer).1 .step).place = .claimed := by
  simp [mutate, claim, whereQueued]

theorem edit_then_turn_claims_edited_item_once :
    claim (mutate ({} : Item) .edit).1 .turn = ⟨.claimed, true, 1⟩ := by
  decide

theorem steer_then_step_claims_original_once :
    claim (mutate ({} : Item) .steer).1 .step = ⟨.claimed, false, 1⟩ := by
  decide

theorem claim_is_idempotent (item : Item) (boundary : Boundary) :
    claim (claim item boundary) boundary = claim item boundary := by
  by_cases h : item.place = .nextStep ∨ (item.place = .nextTurn ∧ boundary = .turn)
  · simp [claim, h]
  · simp [claim, h]

theorem removed_item_stays_removed (ops : List QueueAction) (item : Item)
    (removed : item.place = .removed) : ops.foldl step item = item := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    have unchanged : step item op = item := by
      cases op with
      | change action => cases action <;> simp [step, mutate, pending, removed]
      | take boundary => simp [step, claim, removed]
    simpa only [List.foldl_cons, unchanged] using ih

theorem claimed_item_stays_claimed (ops : List QueueAction) (item : Item)
    (sealed : item.place = .claimed) : ops.foldl step item = item := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    have unchanged : step item op = item := by
      cases op with
      | change action => simp [step, claim_seals_against_stale_action item action sealed]
      | take boundary => simp [step, claim, sealed]
    simpa only [List.foldl_cons, unchanged] using ih

def consistent (item : Item) : Prop :=
  item.claims = if item.place = .claimed then 1 else 0

theorem step_preserves_claim_count (item : Item) (action : QueueAction) (h : consistent item) :
    consistent (step item action) := by
  cases item with
  | mk place edited claims =>
    cases action with
    | change action =>
      cases action <;> cases place <;>
        simp [step, mutate, pending, consistent] at h ⊢ <;> omega
    | take boundary =>
      cases boundary <;> cases place <;> simp [step, claim, consistent] at h ⊢ <;> omega

theorem replay_preserves_claim_count (ops : List QueueAction) (item : Item) (h : consistent item) :
    consistent (ops.foldl step item) := by
  induction ops generalizing item with
  | nil => exact h
  | cons op rest ih => exact ih (step item op) (step_preserves_claim_count item op h)

theorem any_interleaving_claims_at_most_once (ops : List QueueAction) :
    (ops.foldl step ({} : Item)).claims ≤ 1 := by
  have h : consistent (ops.foldl step ({} : Item)) := replay_preserves_claim_count ops {} (by simp [consistent])
  unfold consistent at h
  split at h <;> omega

theorem claims_conserve_order (s q : List String) (ops : List Bool) :
    let r := simulateClaims s q ops
    r.1.flatten ++ (r.2.1 ++ r.2.2) = s ++ q := by
  induction ops generalizing s q with
  | nil => simp [simulateClaims]
  | cons first rest ih =>
    cases first <;> cases q <;> simp [simulateClaims, takeWaiting, List.append_assoc, ih]

theorem draining_preserves_fifo (xs : List String) (first : Nat) :
    (drainOrdinary first xs).map Occurrence.text = xs := by
  induction xs generalizing first with
  | nil => rfl
  | cons x xs ih => simp [drainOrdinary, takeWaiting, ih]

theorem step_then_turn_preserves_order (steered ordinary : List α) :
    let stepBatch := takeWaiting .step steered ordinary
    let turnBatch := takeWaiting .turn [] stepBatch.2
    stepBatch.1 ++ turnBatch.1 ++ turnBatch.2 = steered ++ ordinary := by
  cases ordinary <;> simp [takeWaiting, List.append_assoc]

/-- At a turn boundary at most one ordinary message joins the steered batch. -/
def sharedRefinement (b : Boundary) (steered : List α) : Smh.FnRefinement
    (Model.claimInbox (decide (b = .turn)) steered) (takeWaiting b steered) where
  input := id
  output := id
  agrees := by
    intro x
    cases b <;> cases x <;> simp [takeWaiting, Model.claimInbox]

/-- The live queue retains the same messages after any sequence of claims. -/
def claimsRefinement (steered ordinary : List α) : Smh.Refinement
    (Model.inboxClaims steered ordinary)
    (Smh.Machine.mk (steered, ordinary) (fun q b => ([], (takeWaiting b q.1 q.2).2))) where
  state := id
  event := fun atTurn => some (if atTurn then .turn else .step)
  init := rfl
  step := by
    intro q b
    obtain ⟨steered, ordinary⟩ := q
    cases b <;> cases ordinary <;> rfl

def systemRefinement (steered ordinary : List α) : Smh.Refinement
    (Model.system (Model.initialSystem steered ordinary))
    (Smh.Machine.mk (steered, ordinary) (fun q b => ([], (takeWaiting b q.1 q.2).2))) :=
  (Model.queueProjection steered ordinary).trans (claimsRefinement steered ordinary)

def routedClaims (scope : Model.JournalScope) (initial : {h // scope.ready h}) :
    Smh.Refinement (Model.scopedHost scope initial)
      (Smh.Machine.mk (scope.view initial.val).waiting (fun q b => ([],(takeWaiting b q.1 q.2).2))) :=
  (Model.journalQueues scope initial).trans (claimsRefinement _ _)

theorem waitingAtMixed  :
    Model.promptsSlice.Tracks (fun s => (Model.queuedAt s.prompts true,Model.queuedAt s.prompts false)) :=
  Model.promptsSlice.tracks _ (fun _ => rfl)

def claimInputs : Smh.Refinement (Model.sessionProtocol {} Model.SessionOp.claim)
    (Smh.Machine.mk (([] : List Model.PromptIdentity),([] : List Model.PromptIdentity)) (fun q b => ([],(takeWaiting b q.1 q.2).2))) := Model.claimInputs.trans (claimsRefinement [] [])

theorem claimInputsMixed  :
    Model.promptsSlice.Tracks (claimInputs.state) :=
  Model.promptsSlice.tracks _ (fun _ => rfl)

def claimExecution (sid : Model.SessionId) : Smh.Refinement Model.hostJournal
    (Model.protocolExecution Model.promptsSlice claimInputs Model.claimDecoder) :=
  (Model.journalProjection sid).trans (Model.protocolExecutionProjection Model.promptsSlice claimInputs
    (Model.promptsSlice.tracks _ (fun _ => rfl)) Model.claimDecoder)

theorem claimsRefinementInHost (steered ordinary : List α) :
    Model.HostSubstitution (claimsRefinement steered ordinary) :=
  Model.substituteInHost _

theorem systemRefinementInHost (steered ordinary : List α) :
    Model.HostSubstitution (systemRefinement steered ordinary) :=
  Model.substituteInHost _

theorem claimInputsInHost (sid : Model.SessionId) :
    Model.HostReplayLaw (claimExecution sid) :=
  Model.replayInHost _

end Unit14
