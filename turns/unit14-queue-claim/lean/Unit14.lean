import Model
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

inductive QueueAction | change (mutation : Mutation) | take (boundary : Boundary)

def step (item : Item) : QueueAction → Item
  | .change action => (mutate item action).1
  | .take boundary => claim item boundary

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

structure QueueClaimInput where
  mutation : Mutation
  claimFirst : Bool
  deriving FromJson

structure Occurrence where
  text : String
  turn : Model.TurnNumber
  deriving FromJson, ToJson, DecidableEq

/-- At a turn boundary the inbox drains next-step items first and takes
    at most the head of next-turn. At a step boundary it only drains next-step. -/
def takeWaiting (boundary : Boundary) (steered ordinary : List α) : List α × List α :=
  match boundary, ordinary with
  | .turn, x :: xs => (steered ++ [x], xs)
  | _, _ => (steered, ordinary)

/-- Project repeated claims at successive boundaries, retaining each batch
    (including an empty batch) and the ordinary messages still pending. -/
structure Claims where
  steered : List String
  ordinary : List String
  turnBoundary : List Bool
  deriving FromJson

def simulateClaims (steered ordinary : List String) :
    List Bool → List (List String) × List String × List String
  | [] => ([], steered, ordinary)
  | turn :: rest =>
    let (batch, remaining) := takeWaiting (if turn then .turn else .step) steered ordinary
    let later := simulateClaims [] remaining rest
    (batch :: later.1, later.2)

def claimSchedule (i : Claims) := simulateClaims i.steered i.ordinary i.turnBoundary

theorem claims_conserve_order (s q : List String) (ops : List Bool) :
    let r := simulateClaims s q ops
    r.1.flatten ++ (r.2.1 ++ r.2.2) = s ++ q := by
  induction ops generalizing s q with
  | nil => simp [simulateClaims]
  | cons first rest ih =>
    cases first <;> cases q <;> simp [simulateClaims, takeWaiting, List.append_assoc, ih]

/-- Assign the owning turn while taking each remaining ordinary FIFO head. -/
def drainOrdinary (first : Nat) : List String → List Occurrence
  | [] => []
  | x :: xs => ⟨x, first⟩ :: drainOrdinary (first + 1) (takeWaiting .turn [] (x :: xs)).2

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

structure QueueClaimOutput where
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
  effects : Model.EffectMarkers
  completedTurns : Nat
  deriving FromJson, ToJson

def itemText (item : Item) : String := if item.edited then "edited" else "original"

def webSchedule (i : QueueClaimInput) : QueueClaimOutput := Id.run do
  let initial : Item := {}
  let before := if i.claimFirst then claim initial .turn else initial
  let (after, ok) := mutate before i.mutation
  let phase := if after.place = .nextStep then Boundary.step else Boundary.turn
  let target := claim after phase
  let targetTurn := if after.place = .nextStep then 1 else 2
  let targetRows : List Occurrence := if target.claims = 1 then [⟨itemText target, targetTurn⟩] else []
  let nextTurn := if target.claims = 1 && targetTurn = 2 then 3 else 2
  let expected := targetRows ++ drainOrdinary nextTurn ["next-one", "next-two"]
  let waiting := if after.place = .nextTurn then [itemText after] else []
  let steering := if after.place = .nextStep then [itemText after] else []
  let labels := expected.map Occurrence.text
  return ⟨pending before, before.claims, 0, ok, if ok then none else some "session/queue-item-not-found",
    waiting ++ ["next-one", "next-two"], steering, expected, expected, labels, labels, labels, nextTurn + 1⟩

def judge (i : QueueClaimInput) (out : QueueClaimOutput) : Option String := do
  let e := webSchedule i
  if out.pendingBeforeAction != e.pendingBeforeAction || out.claimedBeforeAction != e.claimedBeforeAction
      || out.admittedBeforeAction != e.admittedBeforeAction then
    return "the request did not reach the intended side of the claim boundary"
  if out.accepted != e.accepted || out.errorCode != e.errorCode then
    return "the Web reply did not reflect which operation won"
  if out.nextTurnAfterAction != e.nextTurnAfterAction || out.nextStepAfterAction != e.nextStepAfterAction then
    return "queue edit, removal, or movement produced the wrong pending state"
  if out.claims != e.claims || out.admissions != e.admissions || out.completedTurns != e.completedTurns then
    return "messages were lost, duplicated, admitted in the wrong turn, or taken out of FIFO order"
  if out.freshModelInput != e.freshModelInput || out.effects != e.effects || out.visibleResults != e.visibleResults then
    return "model input, actual tool effects, or visible results did not match the admitted messages"
  none

inductive QueueOp | edit | remove | steer | turn | step
  deriving FromJson

def QueueOp.mutation : QueueOp → Option Mutation
  | .edit => some .edit
  | .remove => some .remove
  | .steer => some .steer
  | _ => none

def queuedTarget (item : Item) (place : Place) : List (String × String) :=
  if item.place = place then [("target", itemText item)] else []

def queueTrace (ops : List QueueOp) : List Json := Id.run do
  let mut item : Item := {}
  let mut followers := [("next-one", "next-one"), ("next-two", "next-two")]
  let mut claimed : List (String × String) := []
  let mut snapshots := []
  for op in ops do
    let mut receipt := "claim"
    if let some action := op.mutation then
      let (next, ok) := mutate item action
      receipt := if ok then "accepted" else if pending item then "session/steer-unavailable"
                 else "session/queue-item-not-found"
      item := next
    else
      let boundary := match op with | .turn => Boundary.turn | _ => Boundary.step
      let (batch, remaining) := takeWaiting boundary (queuedTarget item .nextStep)
        (queuedTarget item .nextTurn ++ followers)
      claimed := claimed ++ batch
      followers := remaining.filter (fun row => row.1 != "target")
      item := claim item boundary
    snapshots := snapshots ++ [Json.mkObj [("receipt", toJson receipt),
      ("turn", toJson (queuedTarget item .nextTurn ++ followers)),
      ("step", toJson (queuedTarget item .nextStep)), ("claimed", toJson claimed)]]
  return snapshots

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
