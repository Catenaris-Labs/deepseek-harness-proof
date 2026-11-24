import Model
import Lean.Data.Json

open Lean

namespace Unit18

abbrev ProposedCallId := Model.ToolCallId

inductive AttemptPhase | streaming | backingOff | runnable | done | failed | stopped | truncated
  deriving DecidableEq

structure Attempt where
  phase : AttemptPhase := .streaming
  pending : List (ProposedCallId × Bool) := []
  committed : List ProposedCallId := []
  userMessages : Nat := 1
  executed : List ProposedCallId := []
  deriving DecidableEq

inductive AttemptEvent
  | buffer (id : ProposedCallId) (complete : Bool)
  | finish
  | runBatch
  | streamError (canRetry : Bool)
  | retry
  | stop
  | truncate

def step (a : Attempt) (event : AttemptEvent) : Attempt :=
  match a.phase, event with
  | .streaming, .buffer id complete => { a with pending := a.pending ++ [(id, complete)] }
  | .streaming, .streamError canRetry =>
    { a with phase := if canRetry then .backingOff else .failed, pending := [] }
  | .backingOff, .retry => { a with phase := .streaming }
  | .streaming, .finish =>
    { a with
      phase := .runnable
      committed := (a.pending.filter (fun proposal => proposal.2)).map Prod.fst
      pending := [] }
  | .runnable, .runBatch => { a with phase := .done, executed := a.executed ++ a.committed }
  | .streaming, .truncate => { a with phase := .truncated, pending := [] }
  | .streaming, .stop | .backingOff, .stop | .runnable, .stop =>
    { a with phase := .stopped, pending := [], committed := [] }
  | _, _ => a

theorem failed_attempt_does_not_dispatch (a : Attempt) (h : a.phase = .streaming) (canRetry : Bool) :
    let b := step a (.streamError canRetry)
    b.pending = [] ∧ (step b .runBatch).executed = a.executed := by
  cases canRetry <;> simp [step, h]

theorem only_complete_proposals_are_committed (a : Attempt) (h : a.phase = .streaming) (id : ProposedCallId)
    (absent : (id, true) ∉ a.pending) :
    id ∉ (step a .finish).committed := by
  simpa [step, h] using absent

theorem streaming_cannot_dispatch (a : Attempt) (h : a.phase = .streaming) :
    step a .runBatch = a := by simp [step, h]

theorem retry_preserves_user_and_executed_tools (a : Attempt) :
    (step a .retry).userMessages = a.userMessages ∧ (step a .retry).executed = a.executed := by
  cases h : a.phase <;> simp [step, h]

theorem retry_discards_failed_buffer (a : Attempt) (h : a.phase = .streaming) :
    let retry := step (step a (.streamError true)) .retry
    (step (step retry .finish) .runBatch).executed = a.executed := by
  simp [step, h]

theorem user_admitted_once_through_any_attempt_events (a : Attempt) (events : List AttemptEvent) :
    (events.foldl step a).userMessages = a.userMessages := by
  induction events generalizing a with
  | nil => rfl
  | cons event rest ih =>
    change (rest.foldl step (step a event)).userMessages = a.userMessages
    rw [ih]
    cases h : a.phase <;> cases event <;> simp [step, h]

theorem a_committed_batch_runs_at_most_once (a : Attempt) :
    step (step a .runBatch) .runBatch = step a .runBatch := by
  cases h : a.phase <;> simp [step, h]

theorem truncation_blocks_even_complete_calls (a : Attempt) (h : a.phase = .streaming) :
    (step (step a .truncate) .runBatch).executed = a.executed := by
  simp [step, h]

theorem stop_during_backoff_cancels_retry (a : Attempt) (h : a.phase = .backingOff) :
    step (step a .stop) .retry = step a .stop := by
  simp [step, h]

theorem terminal_attempts_ignore_late_events (a : Attempt) (events : List AttemptEvent)
    (closed : a.phase = .stopped ∨ a.phase = .failed ∨ a.phase = .truncated) :
    events.foldl step a = a := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
    have same : step a event = a := by
      rcases closed with h | h | h <;> cases event <;> simp [step, h]
    simpa only [List.foldl_cons, same] using ih

inductive StreamRetryScenario | initialRetry | laterRetry | exhausted | stopBackoff | stopStream | truncated
  deriving DecidableEq, FromJson

inductive Recovery | retry | exhaust | stop

inductive Response | seed | drop (recovery : Recovery) | recover | final | hold | cap

def plan : StreamRetryScenario → List Response
  | .initialRetry => [.drop .retry, .recover, .final]
  | .laterRetry => [.seed, .drop .retry, .recover, .final]
  | .exhausted => [.seed, .drop .retry, .drop .exhaust]
  | .stopBackoff => [.seed, .drop .stop]
  | .stopStream => [.seed, .hold]
  | .truncated => [.seed, .cap]

def observeResponse (a : Attempt) : Response → Attempt
  | .seed => [.buffer ⟨"seed"⟩ true, .finish, .runBatch].foldl step a
  | .recover => [.buffer ⟨"recovered"⟩ true, .finish, .runBatch].foldl step a
  | .final => [AttemptEvent.finish, .runBatch].foldl step a
  | .drop recovery =>
    let buffered := [AttemptEvent.buffer ⟨"failed-complete"⟩ true, .buffer ⟨"failed-partial"⟩ false].foldl step a
    match recovery with
    | .retry => step (step buffered (.streamError true)) .retry
    | .exhaust => step buffered (.streamError false)
    | .stop => step (step buffered (.streamError true)) .stop
  | .hold => [.buffer ⟨"failed-complete"⟩ true, .buffer ⟨"failed-partial"⟩ false, .stop].foldl step a
  | .cap => [.buffer ⟨"failed-complete"⟩ true, .buffer ⟨"failed-partial"⟩ false, .truncate].foldl step a

structure RequestObservation where
  userCopies : Nat
  toolsInHistory : List Model.ToolCallId
  resultsInHistory : List Model.ToolCallId
  deriving DecidableEq, FromJson

/-- A new step reuses committed results. A retried attempt only receives the
same user input and settled history, never the discarded provider buffer. -/
def trace : List Response → Attempt → List RequestObservation × Attempt
  | [], a => ([], a)
  | response :: remaining, a =>
    let ready := if a.phase = .done then { a with phase := .streaming, committed := [] } else a
    if ready.phase = .streaming then
      let current : RequestObservation := ⟨ready.userMessages, ready.executed, ready.executed⟩
      let (history, last) := trace remaining (observeResponse ready response)
      (current :: history, last)
    else ([], ready)

structure StreamRetryOutput where
  requests : List RequestObservation
  retrySteps : List Nat
  startedRetries : Nat
  observedBatches : Nat
  failedAttempts : Nat
  tentativeBatchesIsolated : Bool
  admittedUsers : Nat
  calls : List Model.ToolCallId
  results : List Model.ToolCallId
  fileWrites : List String
  badFileWrites : Nat
  cancelClosedProvider : Bool
  endReason : String
  terminalCount : Nat
  visiblePromptCopies : Nat
  visibleCorrectTerminal : Bool
  deriving FromJson

def judge (scenario : StreamRetryScenario) (out : StreamRetryOutput) : Option String := do
  let (requests, finalState) := trace (plan scenario) {}
  let retries := match scenario with
    | .initialRetry => [1]
    | .laterRetry | .exhausted | .stopBackoff => [2]
    | _ => []
  let failures := match scenario with
    | .exhausted => 2
    | .initialRetry | .laterRetry | .stopBackoff => 1
    | _ => 0
  let terminal := match finalState.phase with
    | .failed => "error:TRANSPORT"
    | .stopped => "aborted:user"
    | .truncated => "max-tokens"
    | .done => "completed"
    | _ => "unsettled"
  let observedBatches := failures + if scenario = .stopStream ∨ scenario = .truncated then 1 else 0
  if out.observedBatches != observedBatches || out.failedAttempts != failures || !out.tentativeBatchesIsolated then
    return "the provider boundary or attempt settlement was not exercised"
  if out.requests != requests || out.admittedUsers != 1 || out.visiblePromptCopies != 1 then
    return "retry changed previously settled tool history or duplicated user admission"
  if out.retrySteps != retries || out.startedRetries != (if scenario = .stopBackoff then 0 else retries.length)
      || out.cancelClosedProvider != decide (scenario = .stopStream) then
    return "retry scheduling and cancellation did not follow the tested order"
  if out.calls != finalState.executed || out.results != finalState.executed
      || out.fileWrites != finalState.executed.map (·.raw) || out.badFileWrites != 0 then
    return "a tentative operation ran, an already completed operation ran again, or a valid operation was lost"
  if out.endReason != terminal || out.terminalCount != 1 || !out.visibleCorrectTerminal then
    return "the turn did not close visibly with the expected terminal outcome"
  none

inductive RetryWireEvent | open | seed | recover | recoverDouble | tentative | tentativeCapped | drop | retry | finish | cap | stopStream | stopBackoff
  deriving FromJson

/-- A successful native batch is followed by a new model step with a fresh
retry budget. Retrying an attempt within a step spends its one retry. -/
def traceSteps (ops : List RetryWireEvent) : List Json := Id.run do
  let mut a : Attempt := {}
  let mut histories : List (List Model.ToolCallId) := []
  let mut scheduled := 0
  let mut started := 0
  let mut failed := 0
  let mut remaining := 1
  let mut rows := #[]
  for op in ops do
    match op with
    | .open => histories := histories ++ [a.executed]
    | .seed | .recover | .recoverDouble =>
      let name := match op with | .seed => ⟨"seed"⟩ | _ => ⟨"recovered"⟩
      a := [AttemptEvent.buffer name true, .finish, .runBatch].foldl step a
      if let .recoverDouble := op then a := step a .runBatch
      a := { a with phase := .streaming, committed := [] }
      remaining := 1
      histories := histories ++ [a.executed]
    | .tentative | .tentativeCapped =>
      let n := histories.length
      a := step (step a (.buffer ⟨s!"unit18-uncommitted-{n}"⟩ true)) (.buffer ⟨s!"unit18-incomplete-{n}"⟩ false)
    | .drop =>
      a := step a (.streamError (remaining > 0))
      failed := failed + 1
      if a.phase = .backingOff then
        remaining := remaining - 1
        scheduled := scheduled + 1
    | .retry =>
      a := step a .retry
      started := started + 1
      histories := histories ++ [a.executed]
    | .finish =>
      a := step (step a .finish) .runBatch
    | .cap =>
      a := step a .truncate
    | .stopStream | .stopBackoff =>
      a := step a .stop
    let ends : List String := match a.phase with
      | .failed => ["error:TRANSPORT"] | .stopped => ["aborted:user"]
      | .truncated => ["max-tokens"] | .done => ["completed"] | _ => []
    let requests := histories.map fun ids => Json.mkObj [("userCopies", toJson a.userMessages),
      ("tools", toJson ids), ("results", toJson ids), ("tentativeTexts", toJson 0)]
    rows := rows.push <| Json.mkObj [("pending", toJson a.pending), ("requests", toJson requests), ("users", toJson a.userMessages),
      ("scheduled", toJson scheduled), ("started", toJson started), ("failed", toJson failed),
      ("calls", toJson a.executed), ("results", toJson a.executed), ("writes", toJson a.executed),
      ("badWrites", toJson ([] : List String)), ("ends", toJson ends)]
  return rows.toList

inductive RetryOp | transport | invalid | tick | stop | nextStep deriving FromJson

structure RetryInput where
  budget : Nat
  ops : List RetryOp
  deriving FromJson

/-- A normal policy retries TRANSPORT only, with a per-step budget. The
clock moves one full delay per tick. Record each retry handler's outcome. -/
def retrySteps (input : RetryInput) : List Json := Id.run do
  let mut a : Attempt := {}
  let mut used := 0
  let mut stepNo := 1
  let mut scheduled : List (Nat × Nat) := []
  let mut started : List (Nat × Nat) := []
  let mut outcomes : List String := []
  let mut rows := #[]
  for op in input.ops do
    match op with
    | .transport | .invalid =>
      let retryable := match op with | .transport => used < input.budget | _ => false
      a := step a (.streamError retryable)
      if a.phase = .backingOff then
        used := used + 1
        scheduled := scheduled ++ [(stepNo, used)]
      else outcomes := outcomes ++ ["fallback"]
    | .tick =>
      if a.phase = .backingOff then
        a := step a .retry
        started := started ++ [(stepNo, used)]
        outcomes := outcomes ++ ["retry"]
    | .stop =>
      if a.phase = .backingOff then outcomes := outcomes ++ ["cancelled"]
      a := step a .stop
    | .nextStep =>
      used := 0
      stepNo := stepNo + 1
      a := {}
    rows := rows.push <| Json.mkObj [("scheduled", toJson scheduled), ("started", toJson started),
      ("outcomes", toJson outcomes)]
  return rows.toList

/-- Only complete buffered calls enter the committed batch. -/
def sharedRefinement (a : Attempt) (streaming : a.phase = .streaming) : Smh.FnRefinement
    (Model.committedCalls (α := ProposedCallId)) (fun pending => (step {a with pending} .finish).committed) where
  input := id
  output := id
  agrees := by
    intro x
    simp [step, streaming, Model.committedCalls]

/-- Discard partial proposals immediately in the projected buffer, and fold all
    terminal phases together. A retry reopens only the backoff state. -/
def bufferView (a : Attempt) : Model.StreamBuffer :=
  ⟨match a.phase with | .streaming => .open | .backingOff => .backoff | .runnable => .ready | _ => .closed,
    if a.phase = .streaming ∨ a.phase = .backingOff then Model.committedCalls a.pending else [],
    if a.phase = .runnable then a.committed else [], a.executed⟩

def bufferOp : AttemptEvent → Model.BufferEvent
  | .buffer k complete => .propose k complete | .finish => .commit | .runBatch => .run
  | .streamError retry => .fail retry | .retry => .retry | .stop => .stop | .truncate => .truncate

def streamRefinement : Smh.Refinement (⟨{},step⟩ : Smh.Machine Attempt AttemptEvent) Model.streamBuffer where
  state := bufferView
  event e := some (bufferOp e)
  init := rfl
  step a e := by
    cases e with
    | buffer id b | streamError b =>
      cases b <;> cases h : a.phase <;>
        simp [step,bufferView,bufferOp,Model.streamBuffer,h,Model.committedCalls,List.filter_append]
    | finish | runBatch | retry | stop | truncate =>
      cases h : a.phase <;> simp [step,bufferView,bufferOp,Model.streamBuffer,h,Model.committedCalls]

def sessionField (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol {} (fun e => .signal k (Model.SurfaceOp.stream e))) Model.streamBuffer :=
  Model.surfaceProjection k _ Model.CallSurface.stream Model.SurfaceOp.stream rfl (by intros; rfl)

theorem session_matches_component (k : Model.CardOccurrence)  (events : List (AttemptEvent)) :
    let r := streamRefinement
    let inputs := events.filterMap r.event
    r.state ((⟨{},step⟩ : Smh.Machine Attempt _).run events) = (sessionField k).state
      ((Model.sessionProtocol {} (fun e => .signal k (.stream e))).run inputs) := by
  apply Model.same_protocol_trace (streamRefinement) (sessionField k)
  simp [sessionField,Model.surfaceProjection]

theorem sessionFieldMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks ((sessionField k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

def sessionFieldExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine Model.streamBuffer :=
  Model.attemptChannel.project k

theorem streamRefinementInHost :
    Model.HostSubstitution (streamRefinement) :=
  Model.substituteInHost _

theorem sessionFieldInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionFieldExecution k)) :=
  Model.replayInHost _

def attemptInput : Model.BufferEvent → AttemptEvent
  | .propose id complete => .buffer id complete
  | .commit => .finish
  | .run => .runBatch
  | .fail retry => .streamError retry
  | .retry => .retry
  | .stop => .stop
  | .truncate => .truncate

theorem streamRefinementNative (k : Model.CardOccurrence) :
    Model.NativeAgreement streamRefinement (sessionFieldExecution k)
      (fun op => ((sessionFieldExecution k).event op).map attemptInput) :=
  Model.nativeBySection _ _ _ (by intro e; cases e <;> rfl)

end Unit18
