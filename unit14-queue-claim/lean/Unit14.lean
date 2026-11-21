import Lean.Data.Json

open Lean

namespace Unit14

inductive Place | nextTurn | nextStep | claimed | removed
  deriving DecidableEq

inductive Boundary | turn | step
  deriving DecidableEq

inductive Mutation | edit | remove | steer
  deriving DecidableEq, FromJson

structure Item where
  place : Place := .nextTurn
  edited : Bool := false
  claims : Nat := 0
  deriving DecidableEq

def pending (item : Item) : Bool :=
  decide (item.place = .nextTurn ∨ item.place = .nextStep)

def mutate (item : Item) : Mutation → Item × Bool
  | .edit => if pending item then ({ item with edited := true }, true) else (item, false)
  | .remove => if pending item then ({ item with place := .removed }, true) else (item, false)
  | .steer =>
    if item.place = .nextTurn then ({ item with place := .nextStep }, true) else (item, false)

/-- A step takes next-step messages. The turn boundary can also take a
next-turn message when it is first in that queue. -/
def claim (item : Item) (boundary : Boundary) : Item :=
  if item.place = .nextStep ∨ (item.place = .nextTurn ∧ boundary = .turn) then
    { item with place := .claimed, claims := item.claims + 1 }
  else item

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

inductive Action | change (mutation : Mutation) | take (boundary : Boundary)

def step (item : Item) : Action → Item
  | .change action => (mutate item action).1
  | .take boundary => claim item boundary

theorem removed_item_stays_removed (ops : List Action) (item : Item)
    (removed : item.place = .removed) : ops.foldl step item = item := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    have unchanged : step item op = item := by
      cases op with
      | change action => cases action <;> simp [step, mutate, pending, removed]
      | take boundary => simp [step, claim, removed]
    simpa only [List.foldl_cons, unchanged] using ih

theorem claimed_item_stays_claimed (ops : List Action) (item : Item)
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

theorem step_preserves_claim_count (item : Item) (action : Action) (h : consistent item) :
    consistent (step item action) := by
  cases item with
  | mk place edited claims =>
    cases action with
    | change action =>
      cases action <;> cases place <;>
        simp [step, mutate, pending, consistent] at h ⊢ <;> omega
    | take boundary =>
      cases boundary <;> cases place <;> simp [step, claim, consistent] at h ⊢ <;> omega

theorem replay_preserves_claim_count (ops : List Action) (item : Item) (h : consistent item) :
    consistent (ops.foldl step item) := by
  induction ops generalizing item with
  | nil => exact h
  | cons op rest ih => exact ih (step item op) (step_preserves_claim_count item op h)

theorem any_interleaving_claims_at_most_once (ops : List Action) :
    (ops.foldl step ({} : Item)).claims ≤ 1 := by
  have h : consistent (ops.foldl step ({} : Item)) := replay_preserves_claim_count ops {} (by simp [consistent])
  unfold consistent at h
  split at h <;> omega

structure Input where
  mutation : Mutation
  claimFirst : Bool
  deriving FromJson

structure Occurrence where
  text : String
  turn : Nat
  deriving FromJson, DecidableEq

structure Output where
  pendingBeforeAction : Bool
  claimedBeforeAction : Nat
  admittedBeforeAction : Nat
  accepted : Bool
  errorCode : Option String
  nextTurnAfterAction : List String
  nextStepAfterAction : List String
  claims : List Occurrence
  admissions : List Occurrence
  freshModelInput : List String
  visibleResults : List String
  effects : List String
  completedTurns : Nat
  deriving FromJson

def itemText (item : Item) : String := if item.edited then "edited" else "original"

def judge (i : Input) (out : Output) : Option String := do
  let initial : Item := {}
  let before := if i.claimFirst then claim initial .turn else initial
  let (after, ok) := mutate before i.mutation
  let phase := if after.place = .nextStep then Boundary.step else Boundary.turn
  let target := claim after phase
  let targetTurn := if after.place = .nextStep then 1 else 2
  let targetRows : List Occurrence := if target.claims = 1 then [⟨itemText target, targetTurn⟩] else []
  let nextTurn := if target.claims = 1 && targetTurn = 2 then 3 else 2
  let expected := targetRows ++ [⟨"next-one", nextTurn⟩, ⟨"next-two", nextTurn + 1⟩]
  if out.pendingBeforeAction != pending before || out.claimedBeforeAction != before.claims
      || out.admittedBeforeAction != 0 then
    return "the request did not reach the intended side of the claim boundary"
  if out.accepted != ok || out.errorCode != (if ok then none else some "session/queue-item-not-found") then
    return "the Web reply did not reflect which operation won"
  let waiting := if after.place = .nextTurn then [itemText after] else []
  let steering := if after.place = .nextStep then [itemText after] else []
  if out.nextTurnAfterAction != waiting ++ ["next-one", "next-two"] || out.nextStepAfterAction != steering then
    return "queue edit, removal, or movement produced the wrong pending state"
  if out.claims != expected || out.admissions != expected || out.completedTurns != nextTurn + 1 then
    return "messages were lost, duplicated, admitted in the wrong turn, or taken out of FIFO order"
  let labels := expected.map Occurrence.text
  if out.freshModelInput != labels || out.effects != labels || out.visibleResults != labels then
    return "model input, actual tool effects, or visible results did not match the admitted messages"
  none

end Unit14
