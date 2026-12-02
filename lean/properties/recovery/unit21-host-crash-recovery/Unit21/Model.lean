import Model
import Lean.Data.Json


/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Unit21

inductive CallState | requested | recorded | result (value : String)
  deriving DecidableEq

inductive End | openTurn | interrupted | completed
  deriving DecidableEq

inductive RecoveredResult | notStarted | unknown | saved (value : String)
  deriving DecidableEq

def outcome : CallState → RecoveredResult
  | .requested => .notStarted
  | .recorded => .unknown
  | .result value => .saved value

structure DurableTurn where
  ending : End := .openTurn
  openStep : Bool := true
  calls : List (Model.ToolCallId × CallState) := []
  effects : Model.EffectMarkers := []
  users : List String := []
  repairs : List (Model.ToolCallId × RecoveredResult) := []
  deriving DecidableEq

def closeInterrupted (turn : DurableTurn) : DurableTurn :=
  if turn.ending = .openTurn then
    { turn with
      ending := .interrupted
      openStep := false
      repairs := turn.calls.filterMap fun (id, call) =>
        match call with
        | .result _ => none
        | pending => some (id, outcome pending) }
  else turn

inductive InboxAdmission | queued | claimed | admitted
  deriving DecidableEq

/-- A recorded claim is still recoverable work until the consuming user
message is committed. Its request and message identities remain the same. -/
def restoreAdmission : InboxAdmission → InboxAdmission
  | .claimed => .queued
  | state => state

/-- Projection of one prompt in an unfinished turn. The original insertion
    remains in the deduplication index after a claim removes it from the queue. -/
abbrev Prompt := Model.PromptIdentity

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

/-- Cold recovery of the inbox. `restore` is the fork's fix (`254a15c`): a claimed message
whose `user/message` is not on disk goes back to its queue. The original `2e39e70` drops it
at the crash boundary (issue 2): `restore := false`. -/
def recoverInbox (restore : Bool) (s : InboxView) : InboxView :=
  let requeue := if restore then s.unconsumed.toList.map InboxEvent.inserted else []
  (requeue ++ [InboxEvent.boundary]).foldl inboxStep s

/-- Ordered queues after replaying the durable inbox prefix. -/
structure RestoredQueues where
  step : List Prompt
  turn : List Prompt

/-- Repair prepends claims in removal order ahead of messages still queued. -/
def restoreTargets (stepClaims turnClaims : List InboxView) (queued : RestoredQueues) (restore : Bool := true) :
    RestoredQueues :=
  let back := fun (claims : List InboxView) => claims.filterMap fun c => (recoverInbox restore c).queued
  ⟨back stepClaims ++ queued.step, back turnClaims ++ queued.turn⟩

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

/-- Each entry describes a claimed message and whether its user/message was committed. -/
def claimedView (entry : Prompt × Bool) : InboxView :=
  let events := [InboxEvent.inserted entry.1, .claimed] ++ (if entry.2 then [.userMessage] else [])
  events.foldl inboxStep {}

structure TargetSchedule where
  admittedStep : Bool
  admittedTurn : Bool
  extraSteps : Option Nat := none
  extraTurns : Option Nat := none
  observeRemaining : Option Bool := none
  boundaries : List Bool
  deriving FromJson

/-- The queues after recovery and at each later boundary, for the original (`restore :=
false`) or the fork. -/
def targetFramesFor (restore : Bool) (i : TargetSchedule) : List (List (Model.PromptRequestId × Model.MessageId)) := Id.run do
  let message := fun (tag : String) => Model.PromptIdentity.mk (⟨"rpc-" ++ tag⟩) (⟨"message-" ++ tag⟩)
  let extras := fun (tag : String) (count : Nat) =>
    (List.range count).map fun n => message (tag ++ toString n)
  let steps := (message "s", i.admittedStep) :: (extras "s" (i.extraSteps.getD 0)).map (·, false)
  let q := restoreTargets (steps.map claimedView) [claimedView (message "t", i.admittedTurn)]
    ⟨[], extras "t" (i.extraTurns.getD 0)⟩ restore
  let (batches, remaining) := claimSchedule q i.boundaries
  let tail := if i.observeRemaining.getD false then [remaining.step, remaining.turn] else []
  return (q.step :: q.turn :: (batches ++ tail)).map fun xs => xs.map fun m => (m.requestId, m.messageId)

def targetFrames := targetFramesFor false

inductive InboxRecoveryScenario | queued | claimed | beforeEffect | afterEffect | afterResult
  deriving DecidableEq, FromJson

structure InboxRecoveryObservation where
  beforeEffects : List String
  recoveredEffects : List String
  afterWakeEffects : List String
  beforeUsers : List String
  lastUsers : List String
  recoveredQueue : List String
  recoveredResults : List (Model.ToolCallId × String)
  nextModelUsers : List String
  nextModelResults : List (Model.ToolCallId × String)
  repairEnds : List String
  passiveReadPreservedDisk : Bool
  prefixUnchanged : Bool
  repairIdempotent : Bool
  sameRequestAccepted : Bool
  restartModelRequests : Nat
  crashes : Nat
  deriving FromJson

def encodeResult : RecoveredResult → String
  | .notStarted => "TOOL_NOT_STARTED"
  | .unknown => "TOOL_OUTCOME_UNKNOWN"
  | .saved result => result

private inductive CutEvent
  | user (text : String) | declare (id : Model.ToolCallId) | start (id : Model.ToolCallId)
  | write (text : String) | result (id : Model.ToolCallId) (value : String)

private def cutEvent (s : DurableTurn) : CutEvent → DurableTurn
  | .user text => { s with users := s.users ++ [text] }
  | .declare id => { s with calls := s.calls ++ [(id,.requested)] }
  | .start id => { s with calls := s.calls.map fun c => if c.1 = id then (id,.recorded) else c }
  | .write text => { s with effects := s.effects ++ [text] }
  | .result id v => { s with calls := s.calls.map fun c => if c.1 = id then (id,.result v) else c }

private def cutState (scenario : InboxRecoveryScenario) : DurableTurn :=
  let started : List CutEvent := [.user "U21_TOOL", .declare ⟨"u21-prior"⟩, .declare ⟨"u21-target"⟩,
    .declare ⟨"u21-tail"⟩, .start ⟨"u21-prior"⟩, .write "prior", .result ⟨"u21-prior"⟩ "prior", .start ⟨"u21-target"⟩]
  let events : List CutEvent := match scenario with
    | .queued => [.user "U21_LEAD"]
    | .claimed => []
    | .beforeEffect => started
    | .afterEffect => started ++ [.write "target"]
    | .afterResult => started ++ [.write "target", .result ⟨"u21-target"⟩ "target",
        .start ⟨"u21-tail"⟩, .write "tail", .result ⟨"u21-tail"⟩ "tail"]
  events.foldl cutEvent {}

private def crashCut (scenario : InboxRecoveryScenario) :=
  let s := cutState scenario
  (s.effects, s.users, s.calls.map fun (id, call) => (id, encodeResult (outcome call)))

inductive HostAction | cut | crash | cold | retry | wake
  deriving FromJson

structure RecoveryInput where
  scenario : InboxRecoveryScenario
  restore : Bool
  ops : List HostAction
  deriving FromJson

def hostSteps (i : RecoveryInput) : List Json := Id.run do
  let prompt : Prompt := ⟨⟨"original"⟩, ⟨"original-message"⟩⟩
  let mut state : InboxView := {}
  let mut journal : DurableTurn := {}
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

def judge (scenario : InboxRecoveryScenario) (out : InboxRecoveryObservation) : Option String := do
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
    | .queued => [.inserted ⟨⟨"request"⟩, ⟨"U21_QUEUED"⟩⟩]
    | .claimed => [.inserted ⟨⟨"request"⟩, ⟨"U21_CLAIMED"⟩⟩, .claimed]
    | _ => []
  let recovered := recoverInbox true (inbox.foldl inboxStep {})
  let pending := recovered.queued.toList.map (fun m => m.messageId.raw)
  if out.recoveredQueue != pending || out.lastUsers != users ++ pending ++ ["U21_WAKE"]
      || out.nextModelUsers != users ++ pending ++ ["U21_WAKE"] then
    return "a durably accepted prompt without a user/message must remain recoverable"
  none

structure ObserveInput where
  scenario : InboxRecoveryScenario
  deriving FromJson

/-- The semantic model's prediction of the Web crash-recovery observation for one crash
cut: the frames of `hostSteps` (with restoration) along the suite's operations, ending
with one more retry when an input was restored, and the facts `judge` accepts. -/
def observeFor (restore : Bool) (i : ObserveInput) : Json :=
  let (effects, users, expected) := crashCut i.scenario
  let inbox : List InboxEvent := match i.scenario with
    | .queued => [.inserted ⟨⟨"request"⟩, ⟨"U21_QUEUED"⟩⟩]
    | .claimed => [.inserted ⟨⟨"request"⟩, ⟨"U21_CLAIMED"⟩⟩, .claimed]
    | _ => []
  let pending := (recoverInbox restore (inbox.foldl inboxStep {})).queued.toList.map (fun m => m.messageId.raw)
  let ops : List HostAction := [.cut, .crash, .cold, .retry, .crash, .cold, .retry, .wake] ++
    (if pending.isEmpty then [] else [.retry])
  let later := users ++ pending ++ ["U21_WAKE"]
  Json.mkObj [
    ("frames", toJson (hostSteps ⟨i.scenario, restore, ops⟩)),
    ("beforeEffects", toJson effects), ("recoveredEffects", toJson effects), ("afterWakeEffects", toJson effects),
    ("beforeUsers", toJson users), ("lastUsers", toJson later), ("recoveredQueue", toJson pending),
    ("recoveredResults", toJson expected), ("nextModelUsers", toJson later), ("nextModelResults", toJson expected),
    ("repairEnds", toJson ["interrupted"]), ("passiveReadPreservedDisk", toJson true), ("prefixUnchanged", toJson true),
    ("repairIdempotent", toJson true), ("sameRequestAccepted", toJson true), ("restartModelRequests", toJson (0 : Nat)),
    ("crashes", toJson (2 : Nat))]

inductive PromptOp | insert | claim | admit | remove | closeStep
  deriving FromJson

/-- The original fixture message has two distinct identifiers. Only an unconsumed
    claim contributes a synthetic insertion at the crash boundary. -/
def restoredPromptsFor (restore : Bool) (ops : List PromptOp) : List (Model.PromptRequestId × Model.MessageId) :=
  let msg : Prompt := ⟨⟨"rpc-A"⟩, ⟨"message-A"⟩⟩
  let events := ops.map fun
    | .insert => InboxEvent.inserted msg
    | .claim => .claimed
    | .admit => .userMessage
    | .remove => .cancelled
    | .closeStep => .boundary
  let s := events.foldl inboxStep {}
  if s.unconsumed.isSome then
    (recoverInbox restore s).queued.toList.map fun p => (p.requestId, p.messageId)
  else []

def restoredPrompts := restoredPromptsFor false
def observe := observeFor false

/-- Replay a single request using the unit's actual deduplication, inbox, and repair rules. -/
def requestMachine (restore : Bool) (msg : Prompt) : Smh.Machine InboxView Model.ClaimRecoveryOp where
  init := {}
  step s
    | .submit => (retryEvents s msg).foldl inboxStep s
    | .claim => inboxStep s .claimed
    | .recordUser => inboxStep s .userMessage
    | .restart => recoverInbox restore s

def promptView (msg : Prompt) : Model.PromptLocation → InboxView
  | .unseen => {}
  | .queued => { seen := true, queued := some msg }
  | .claimed => { seen := true, unconsumed := some msg }
  | .recorded => { seen := true, user := some msg }
  | .lost | .steering => { seen := true }

end Unit21
