import Lean.Data.Json

open Lean

namespace Unit21

inductive CallState | requested | recorded | result (value : String)
  deriving DecidableEq

inductive End | openTurn | interrupted | completed
  deriving DecidableEq

inductive Result | notStarted | unknown | saved (value : String)
  deriving DecidableEq

def outcome : CallState → Result
  | .requested => .notStarted
  | .recorded => .unknown
  | .result value => .saved value

structure Turn where
  ending : End := .openTurn
  openStep : Bool := true
  calls : List (String × CallState) := []
  effects : List String := []
  users : List String := []
  repairs : List (String × Result) := []
  deriving DecidableEq

def closeInterrupted (turn : Turn) : Turn :=
  if turn.ending = .openTurn then
    { turn with
      ending := .interrupted
      openStep := false
      repairs := turn.calls.filterMap fun (id, call) =>
        match call with
        | .result _ => none
        | pending => some (id, outcome pending) }
  else turn

theorem recorded_without_result_remains_unknown : outcome .recorded = .unknown := by rfl

theorem proposed_without_record_is_not_started : outcome .requested = .notStarted := by rfl

theorem recovery_keeps_durable_result (value : String) : outcome (.result value) = .saved value := by rfl

theorem recovery_keeps_calls_and_users (turn : Turn) :
    (closeInterrupted turn).calls = turn.calls ∧ (closeInterrupted turn).users = turn.users := by
  by_cases h : turn.ending = .openTurn <;> simp [closeInterrupted, h]

theorem recovery_has_no_tool_side_effect (turn : Turn) :
    (closeInterrupted turn).effects = turn.effects := by
  by_cases h : turn.ending = .openTurn <;> simp [closeInterrupted, h]

theorem crash_closes_open_turn_and_step (turn : Turn) (openEnd : turn.ending = .openTurn) :
    (closeInterrupted turn).ending = .interrupted ∧ (closeInterrupted turn).openStep = false := by
  simp [closeInterrupted, openEnd]

theorem recovery_does_not_modify_completed_turn (turn : Turn) (closed : turn.ending = .completed) :
    closeInterrupted turn = turn := by simp [closeInterrupted, closed]

theorem repeating_recovery_is_idempotent (turn : Turn) :
    closeInterrupted (closeInterrupted turn) = closeInterrupted turn := by
  by_cases h : turn.ending = .openTurn <;> simp [closeInterrupted, h]

theorem repair_never_fabricates_a_successful_tool_result (turn : Turn)
    (openEnd : turn.ending = .openTurn) (id value : String) :
    (id, Result.saved value) ∉ (closeInterrupted turn).repairs := by
  simp only [closeInterrupted, openEnd, ite_true, List.mem_filterMap]
  rintro ⟨⟨key, state⟩, _, repair⟩
  cases state <;> simp [outcome] at repair

theorem same_durable_call_has_same_unknown_result_before_and_after_effect
    (first second : Turn) (sameEnd : first.ending = second.ending) (sameCalls : first.calls = second.calls) :
    (closeInterrupted first).repairs = (closeInterrupted second).repairs ∨ first.ending ≠ .openTurn := by
  by_cases h : first.ending = .openTurn
  · simp [closeInterrupted, h, ← sameEnd, sameCalls]
  · exact Or.inr h

inductive Admission | queued | claimed | admitted
  deriving DecidableEq

/-- A recorded claim is still recoverable work until the consuming user
message is committed. Its request and message identities remain the same. -/
def restoreAdmission : Admission → Admission
  | .claimed => .queued
  | state => state

theorem unclaimed_input_stays_queued : restoreAdmission .queued = .queued := by rfl

theorem claim_without_durable_admission_remains_recoverable :
    restoreAdmission .claimed = .queued := by rfl

theorem admitted_input_is_not_requeued : restoreAdmission .admitted = .admitted := by rfl

/-- Projection of one prompt in an unfinished turn. The original insertion
    remains in the deduplication index after a claim removes it from the queue. -/
structure Prompt where
  requestId : String
  messageId : String
  deriving DecidableEq

inductive InboxEvent
  | inserted (msg : Prompt)
  | claimed | userMessage | cancelled | boundary
  deriving DecidableEq

structure InboxView where
  seen : Bool := false
  queued : Option Prompt := none
  unconsumed : Option Prompt := none
  user : Option Prompt := none
  deriving DecidableEq

def inboxStep (s : InboxView) : InboxEvent → InboxView
  | .inserted msg => { s with seen := true, queued := some msg, unconsumed := none }
  | .claimed =>
    match s.queued with
    | some msg => { s with queued := none, unconsumed := some msg }
    | none => s
  | .userMessage =>
    match s.unconsumed with
    | some msg => { s with user := some msg, unconsumed := none }
    | none => s
  | .cancelled => { s with queued := none, unconsumed := none }
  | .boundary => { s with unconsumed := none }

/-- In this projection a retry is for the same request. The RPC acknowledges
    both branches; only the first admission appends an insertion. See pinned
    packages/api/session-controller/src/commands.ts:325,350 (hasPromptRequest). -/
def retryEvents (s : InboxView) (msg : Prompt) : List InboxEvent :=
  if s.seen then [] else [.inserted msg]

def recoverInbox (restore : Bool) (s : InboxView) : InboxView :=
  let requeue := if restore then s.unconsumed.toList.map InboxEvent.inserted else []
  (requeue ++ [InboxEvent.boundary]).foldl inboxStep s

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

/-- Ordered queues after replaying the durable inbox prefix. -/
structure RestoredQueues where
  step : List Prompt
  turn : List Prompt

/-- Repair prepends claims in removal order ahead of messages still queued. -/
def restoreTargets (stepClaims turnClaims : List InboxView) (queued : RestoredQueues) : RestoredQueues :=
  let restore := fun (claims : List InboxView) => claims.filterMap fun c => (recoverInbox true c).queued
  ⟨restore stepClaims ++ queued.step, restore turnClaims ++ queued.turn⟩

/-- A step drains steered messages. A turn also takes the first ordinary one. -/
def takeRestored (q : RestoredQueues) (atTurn : Bool) : List Prompt × RestoredQueues :=
  if atTurn then (q.step ++ q.turn.take 1, ⟨[], q.turn.drop 1⟩)
  else (q.step, ⟨[], q.turn⟩)

def claimSchedule (q : RestoredQueues) : List Bool → List (List Prompt) × RestoredQueues
  | [] => ([], q)
  | atTurn :: rest =>
    let (batch, next) := takeRestored q atTurn
    let (later, remaining) := claimSchedule next rest
    (batch :: later, remaining)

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

/-- Each entry describes a claimed message and whether its user/message was committed. -/
def claimedView (entry : Prompt × Bool) : InboxView :=
  let events := [InboxEvent.inserted entry.1, .claimed] ++ (if entry.2 then [.userMessage] else [])
  events.foldl inboxStep {}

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

structure TargetSchedule where
  admittedStep : Bool
  admittedTurn : Bool
  extraSteps : Option Nat := none
  extraTurns : Option Nat := none
  observeRemaining : Option Bool := none
  boundaries : List Bool
  deriving FromJson

def targetFrames (i : TargetSchedule) : List (List (String × String)) := Id.run do
  let message := fun (tag : String) => Prompt.mk ("rpc-" ++ tag) ("message-" ++ tag)
  let extras := fun (tag : String) (count : Nat) =>
    (List.range count).map fun n => message (tag ++ toString n)
  let steps := (message "s", i.admittedStep) :: (extras "s" (i.extraSteps.getD 0)).map (·, false)
  let q := restoreTargets (steps.map claimedView) [claimedView (message "t", i.admittedTurn)]
    ⟨[], extras "t" (i.extraTurns.getD 0)⟩
  let (batches, remaining) := claimSchedule q i.boundaries
  let tail := if i.observeRemaining.getD false then [remaining.step, remaining.turn] else []
  return (q.step :: q.turn :: (batches ++ tail)).map fun xs => xs.map fun m => (m.requestId, m.messageId)

inductive Scenario | queued | claimed | beforeEffect | afterEffect | afterResult
  deriving DecidableEq, FromJson

structure Observation where
  beforeEffects : List String
  recoveredEffects : List String
  afterWakeEffects : List String
  beforeUsers : List String
  lastUsers : List String
  recoveredQueue : List String
  recoveredResults : List (String × String)
  nextModelUsers : List String
  nextModelResults : List (String × String)
  repairEnds : List String
  passiveReadPreservedDisk : Bool
  prefixUnchanged : Bool
  repairIdempotent : Bool
  sameRequestAccepted : Bool
  restartModelRequests : Nat
  crashes : Nat
  deriving FromJson

def encodeResult : Result → String
  | .notStarted => "TOOL_NOT_STARTED"
  | .unknown => "TOOL_OUTCOME_UNKNOWN"
  | .saved result => result

private inductive CutEvent
  | user (text : String) | declare (id : String) | start (id : String)
  | write (text : String) | result (id value : String)

private def cutEvent (s : Turn) : CutEvent → Turn
  | .user text => { s with users := s.users ++ [text] }
  | .declare id => { s with calls := s.calls ++ [(id,.requested)] }
  | .start id => { s with calls := s.calls.map fun c => if c.1 = id then (id,.recorded) else c }
  | .write text => { s with effects := s.effects ++ [text] }
  | .result id v => { s with calls := s.calls.map fun c => if c.1 = id then (id,.result v) else c }

private def cutState (scenario : Scenario) : Turn :=
  let started : List CutEvent := [.user "U21_TOOL", .declare "u21-prior", .declare "u21-target",
    .declare "u21-tail", .start "u21-prior", .write "prior", .result "u21-prior" "prior", .start "u21-target"]
  let events : List CutEvent := match scenario with
    | .queued => [.user "U21_LEAD"]
    | .claimed => []
    | .beforeEffect => started
    | .afterEffect => started ++ [.write "target"]
    | .afterResult => started ++ [.write "target", .result "u21-target" "target",
        .start "u21-tail", .write "tail", .result "u21-tail" "tail"]
  events.foldl cutEvent {}

private def crashCut (scenario : Scenario) :=
  let s := cutState scenario
  (s.effects, s.users, s.calls.map fun (id, call) => (id, encodeResult (outcome call)))

inductive HostAction | cut | crash | cold | retry | wake
  deriving FromJson
structure RecoveryInput where
  scenario : Scenario
  restore : Bool
  ops : List HostAction
  deriving FromJson

def hostSteps (i : RecoveryInput) : List Json := Id.run do
  let prompt : Prompt := ⟨"original", "original-message"⟩
  let mut state : InboxView := {}
  let mut journal : Turn := {}
  let mut online := true
  let mut seeded := false
  let mut frames := []
  for op in i.ops do
    match op with
    | .cut =>
      if !seeded && online then
        seeded := true
        journal := cutState i.scenario
        let initial := inboxStep {} (.inserted prompt)
        state := match i.scenario with
          | .queued => initial
          | .claimed => inboxStep initial .claimed
          | _ => inboxStep (inboxStep initial .claimed) .userMessage
    | .crash => online := false
    | .cold =>
      if !online then
        online := true
        journal := closeInterrupted journal
        state := recoverInbox i.restore state
    | .retry => if online then state := (retryEvents state prompt).foldl inboxStep state
    | .wake => if online then state := [.claimed,.userMessage].foldl inboxStep state
    let results := journal.calls.filterMap fun (id, call) => match call with
      | .result value => some (id, value)
      | _ => (journal.repairs.lookup id).map fun r => (id, encodeResult r)
    frames := frames ++ [Json.mkObj [("queued", toJson state.queued.isSome),
      ("admissions", toJson state.user.toList.length), ("effects",toJson journal.effects),
      ("results",toJson results)]]
  return frames

def judge (scenario : Scenario) (out : Observation) : Option String := do
  let (effects, users, expected) := crashCut scenario
  if !out.passiveReadPreservedDisk || !out.prefixUnchanged || !out.repairIdempotent
      || !out.sameRequestAccepted || out.crashes != 2 || out.repairEnds != ["interrupted"] then
    return "physical recovery, log preservation, or idempotent terminal repair was not demonstrated"
  if out.beforeEffects != effects || out.recoveredEffects != effects || out.afterWakeEffects != effects
      || out.restartModelRequests != 0 then
    return "recovery lost an existing effect or automatically replayed work"
  if out.beforeUsers != users || out.recoveredResults != expected || out.nextModelResults != expected then
    return "durable user messages or tool outcomes were missing or misclassified"
  let inbox : List InboxEvent := match scenario with
    | .queued => [.inserted ⟨"request", "U21_QUEUED"⟩]
    | .claimed => [.inserted ⟨"request", "U21_CLAIMED"⟩, .claimed]
    | _ => []
  let recovered := recoverInbox true (inbox.foldl inboxStep {})
  let pending := recovered.queued.toList.map Prompt.messageId
  if out.recoveredQueue != pending || out.lastUsers != users ++ pending ++ ["U21_WAKE"]
      || out.nextModelUsers != users ++ pending ++ ["U21_WAKE"] then
    return "a durably accepted prompt without a user/message must remain recoverable"
  none

inductive PromptOp | insert | claim | admit | remove | closeStep
  deriving FromJson

/-- The original fixture message has two distinct identifiers. Only an unconsumed
    claim contributes a synthetic insertion at the crash boundary. -/
def restoredPrompts (ops : List PromptOp) : List (String × String) :=
  let msg : Prompt := ⟨"rpc-A", "message-A"⟩
  let events := ops.map fun
    | .insert => InboxEvent.inserted msg
    | .claim => .claimed
    | .admit => .userMessage
    | .remove => .cancelled
    | .closeStep => .boundary
  let s := events.foldl inboxStep {}
  if s.unconsumed.isSome then
    (recoverInbox true s).queued.toList.map fun p => (p.requestId, p.messageId)
  else []

end Unit21
