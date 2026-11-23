import Lean.Data.Json

open Lean

namespace Unit17

inductive Turn | live | stopping | stopped
  deriving DecidableEq

inductive Approval | none | pending | allowed | cancelled
  deriving DecidableEq

inductive Tool | absent | waiting | ready | running | skipped | aborted
  deriving DecidableEq

structure State where
  turn : Turn := .live
  approval : Approval := .none
  tool : Tool := .absent
  writes : Nat := 0
  text : List String := []
  endings : Nat := 0
  deriving DecidableEq

inductive Event
  | approval | output (text : String) | toolRequest | dispatch | write
  | stop | drained | close

def stop (state : State) : State :=
  { state with
    turn := .stopping
    approval := if state.approval = .pending then .cancelled else state.approval
    tool := if state.tool = .waiting ∨ state.tool = .ready then .skipped else state.tool }

def liveStep (state : State) : Event → State
  | .approval =>
    if state.approval = .pending ∧ state.tool = .waiting then
      { state with approval := .allowed, tool := .ready }
    else state
  | .output text => { state with text := state.text ++ [text] }
  | .toolRequest =>
    if state.tool = .absent then { state with tool := .waiting, approval := .pending } else state
  | .dispatch => if state.tool = .ready then { state with tool := .running } else state
  | .write => if state.tool = .running then { state with writes := state.writes + 1 } else state
  | .stop => stop state
  | .drained | .close => state

def drainingStep (state : State) : Event → State
  | .drained => if state.tool = .running then { state with tool := .aborted } else state
  | .close =>
    if state.tool = .running then state
    else { state with turn := .stopped, endings := state.endings + 1 }
  | _ => state

def step (state : State) (event : Event) : State :=
  match state.turn with
  | .live => liveStep state event
  | .stopping => drainingStep state event
  | .stopped => state

theorem approved_but_undispatched_call_is_skipped (state : State)
    (live : state.turn = .live) (ready : state.tool = .ready) :
    (step state .stop).tool = .skipped := by
  simp [step, live, liveStep, stop, ready]

theorem stopping_cancels_pending_approval (state : State)
    (live : state.turn = .live) (pending : state.approval = .pending) :
    (step state .stop).approval = .cancelled := by
  simp [step, live, liveStep, stop, pending]

theorem stopping_preserves_settled_approval (state : State)
    (live : state.turn = .live) (allowed : state.approval = .allowed) :
    (step state .stop).approval = .allowed := by
  simp [step, live, liveStep, stop, allowed]

theorem stopping_preserves_existing_text_and_writes (state : State) :
    (step state .stop).text = state.text ∧ (step state .stop).writes = state.writes := by
  cases h : state.turn <;> simp [step, h, liveStep, drainingStep, stop]

theorem late_events_cannot_dispatch_or_extend_output (state : State) (late : String)
    (stopping : state.turn ≠ .live) :
    [Event.approval, .output late, .toolRequest, .dispatch].foldl step state = state := by
  cases h : state.turn <;> simp_all [List.foldl, step, drainingStep]

theorem active_tool_must_drain_before_close (state : State)
    (stopping : state.turn = .stopping) (running : state.tool = .running) :
    step state .close = state ∧ (step state .drained).tool = .aborted := by
  simp [step, stopping, drainingStep, running]

theorem a_drained_turn_closes_once (state : State)
    (stopping : state.turn = .stopping) (drained : state.tool ≠ .running) :
    (step state .close).turn = .stopped ∧
    (step (step state .close) .close).endings = state.endings + 1 := by
  simp [step, stopping, drainingStep, drained]

theorem stopped_is_terminal (state : State) (events : List Event) (stopped : state.turn = .stopped) :
    events.foldl step state = state := by
  induction events with
  | nil => rfl
  | cons event rest ih => simpa [List.foldl_cons, step, stopped] using ih

theorem stop_never_goes_live_again (state : State) (events : List Event) (stopping : state.turn ≠ .live) :
    (events.foldl step state).turn ≠ .live := by
  induction events generalizing state with
  | nil => exact stopping
  | cons event rest ih =>
    apply ih
    cases h : state.turn with
    | live => exact False.elim (stopping h)
    | stopping =>
      cases event <;> simp [step, h, drainingStep] <;> split <;> simp_all
    | stopped => simp [step, h]

theorem stopped_trace_preserves_delivered_prefix (state : State) (events : List Event)
    (stopping : state.turn ≠ .live) :
    (events.foldl step state).text = state.text ∧ (events.foldl step state).writes = state.writes := by
  induction events generalizing state with
  | nil => exact ⟨rfl, rfl⟩
  | cons event rest ih =>
    have nextNonlive := stop_never_goes_live_again state [event] stopping
    have next := ih (step state event) nextNonlive
    have preserves : (step state event).text = state.text ∧ (step state event).writes = state.writes := by
      cases h : state.turn with
      | live => exact False.elim (stopping h)
      | stopping => cases event <;> simp [step, h, drainingStep] <;> split <;> simp_all
      | stopped => simp [step, h]
    exact ⟨next.1.trans preserves.1, next.2.trans preserves.2⟩

inductive Scenario | pendingApproval | beforeDispatch | running | lateText | lateTool
  deriving DecidableEq, FromJson

def setup (scenario : Scenario) : State :=
  let initial : State := { text := ["UNIT17_ALREADY_VISIBLE"] }
  match scenario with
  | .lateText | .lateTool => initial
  | .pendingApproval => step initial .toolRequest
  | .beforeDispatch => step (step initial .toolRequest) .approval
  | .running => [Event.toolRequest, .approval, .dispatch, .write].foldl step initial

def approvalLog : Approval → List String
  | .allowed => ["allowed-once"]
  | .cancelled => ["cancelled"]
  | .pending | .none => []

def resultCode : Tool → Option String
  | .skipped => some "ABORTED_BEFORE_DISPATCH"
  | .aborted => some "ABORTED"
  | _ => none

structure Output where
  beforeApproval : List String
  afterApproval : List String
  baselineBefore : List String
  baselineAfter : List String
  targetBefore : List String
  targetAfter : List String
  followerWrites : Nat
  toolCode : Option String
  followerCode : Option String
  processGone : Option Bool
  lateApprovalDelivered : Bool
  lateModelAttempt : Option String
  interrupted : Bool
  visibleBefore : Bool
  visibleAfter : Bool
  visibleAfterReload : Bool
  assistantText : List String
  modelCalls : Nat
  stopAccepted : Bool
  endKind : String
  endCause : String
  endings : Nat
  deriving FromJson

def judge (scenario : Scenario) (out : Output) : Option String := do
  let initial := setup scenario
  let finished := [Event.stop, .approval, .drained, .close].foldl step initial
  let writing := fun (state : State) => if state.writes = 0 then [] else ["started"]
  let modelCase := scenario = .lateText ∨ scenario = .lateTool
  if out.beforeApproval != approvalLog initial.approval || out.afterApproval != approvalLog finished.approval
      || out.lateApprovalDelivered != !decide modelCase then
    return "approval timing or late delivery did not match the requested case"
  if out.targetBefore != writing initial || out.targetAfter != writing finished || out.followerWrites != 0
      || out.baselineBefore != ["baseline"] || out.baselineAfter != ["baseline"]
      || out.processGone != (if scenario = .running then some true else none) then
    return "a file effect was lost, a skipped body ran, or the started process did not drain"
  if out.toolCode != resultCode finished.tool
      || out.followerCode != (if modelCase then none else some "ABORTED_BEFORE_DISPATCH") then
    return "the tool outcomes did not distinguish running and undispatched calls"
  let lateModel := if scenario = .lateText then some "text" else if scenario = .lateTool then some "tool" else none
  if out.lateModelAttempt != lateModel || out.interrupted != decide modelCase || out.assistantText != finished.text
      || !out.visibleBefore || !out.visibleAfter || !out.visibleAfterReload || out.modelCalls != 2 then
    return "the observed text was lost or a cancelled model attempt entered the transcript"
  if !out.stopAccepted || out.endKind != "aborted" || out.endCause != "user" || out.endings != finished.endings then
    return "the turn did not terminate once with a user cancellation"
  none

inductive Boundary | prefixShown | request | allow | dispatchWrite | stopHeld | stopAndClose
  | lateReply | releaseWrapper | lateText | lateTool
  deriving FromJson

private def drainAndClose (s : State) := step (step s .drained) .close

private def applyBoundary (s : State) : Boundary → State
  | .prefixShown => step s (.output "UNIT17_ALREADY_VISIBLE")
  | .request => step s .toolRequest
  | .allow | .lateReply => step s .approval
  | .dispatchWrite => step (step s .dispatch) .write
  | .stopHeld => step s .stop
  | .stopAndClose => drainAndClose (step s .stop)
  | .releaseWrapper => drainAndClose (step s .dispatch)
  | .lateText => drainAndClose (step s (.output "UNIT17_LATE_TEXT"))
  | .lateTool => drainAndClose (step (step s .toolRequest) .dispatch)

def traceSteps (ops : List Boundary) : List Json := Id.run do
  let mut s : State := {}
  let mut rows := #[]
  for op in ops do
    s := applyBoundary s op
    let closed := s.turn = .stopped
    let results := if closed then (resultCode s.tool).toList else []
    rows := rows.push <| Json.mkObj [("text", toJson s.text), ("aborted", toJson (decide (s.turn ≠ .live))),
      ("asked", toJson (if s.approval = .none then 0 else 1)), ("answers", toJson (approvalLog s.approval)),
      ("writes", toJson (List.replicate s.writes "started")), ("followerWrites", toJson ([] : List String)),
      ("results", toJson results), ("ends", toJson (List.replicate s.endings "aborted:user"))]
  return rows.toList

inductive PipelineOp | allow | enter | finish | stop deriving FromJson

/-- The pre-execute gate is held at entry. Releasing the execute wrapper
and returning from an already-started body are independent inputs. -/
def pipelineSteps (ops : List PipelineOp) : List Json := Id.run do
  let mut s := step {} .toolRequest
  let mut wrapper := false
  let mut result : Option String := none
  let mut rows := #[]
  for op in ops do
    match op with
    | .stop => s := step s .stop
    | .allow =>
      s := step s .approval
      if s.tool = .ready then wrapper := true
      else if result.isNone then result := resultCode s.tool
    | .enter =>
      s := step (step s .dispatch) .write
      if result.isNone then result := resultCode s.tool
    | .finish =>
      s := step s .drained
      if result.isNone then result := (resultCode s.tool).orElse fun _ => some "ok"
    rows := rows.push <| Json.mkObj [("wrapper", toJson wrapper), ("writes", toJson s.writes),
      ("aborted", toJson (decide (s.turn ≠ .live))), ("result", toJson result)]
  return rows.toList

end Unit17
