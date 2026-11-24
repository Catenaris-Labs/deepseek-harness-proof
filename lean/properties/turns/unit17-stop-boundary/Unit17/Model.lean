import Model
import Lean.Data.Json


/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Unit17

inductive TurnPhase | live | stopping | stopped
  deriving DecidableEq

inductive StopBoundaryApproval | none | pending | allowed | cancelled
  deriving DecidableEq

inductive ToolPhase | absent | waiting | ready | running | skipped | aborted
  deriving DecidableEq

structure StopBoundaryState where
  turn : TurnPhase := .live
  approval : StopBoundaryApproval := .none
  tool : ToolPhase := .absent
  writes : Nat := 0
  text : List String := []
  endings : Nat := 0
  deriving DecidableEq

inductive StopBoundaryEvent
  | approval | output (text : String) | toolRequest | dispatch | write
  | stop | drained | close

def stop (state : StopBoundaryState) : StopBoundaryState :=
  { state with
    turn := .stopping
    approval := if state.approval = .pending then .cancelled else state.approval
    tool := if state.tool = .waiting ∨ state.tool = .ready then .skipped else state.tool }

def liveStep (state : StopBoundaryState) : StopBoundaryEvent → StopBoundaryState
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

def drainingStep (state : StopBoundaryState) : StopBoundaryEvent → StopBoundaryState
  | .drained => if state.tool = .running then { state with tool := .aborted } else state
  | .close =>
    if state.tool = .running then state
    else { state with turn := .stopped, endings := state.endings + 1 }
  | _ => state

def step (state : StopBoundaryState) (event : StopBoundaryEvent) : StopBoundaryState :=
  match state.turn with
  | .live => liveStep state event
  | .stopping => drainingStep state event
  | .stopped => state

inductive TurnStopScenario | pendingApproval | beforeDispatch | running | lateText | lateTool
  deriving DecidableEq, FromJson

def setup (scenario : TurnStopScenario) : StopBoundaryState :=
  let initial : StopBoundaryState := { text := ["UNIT17_ALREADY_VISIBLE"] }
  match scenario with
  | .lateText | .lateTool => initial
  | .pendingApproval => step initial .toolRequest
  | .beforeDispatch => step (step initial .toolRequest) .approval
  | .running => [StopBoundaryEvent.toolRequest, .approval, .dispatch, .write].foldl step initial

def approvalLog : StopBoundaryApproval → List String
  | .allowed => ["allowed-once"]
  | .cancelled => ["cancelled"]
  | .pending | .none => []

def resultCode : ToolPhase → Option String
  | .skipped => some "ABORTED_BEFORE_DISPATCH"
  | .aborted => some "ABORTED"
  | _ => none

structure TurnStopOutput where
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

def judge (scenario : TurnStopScenario) (out : TurnStopOutput) : Option String := do
  let initial := setup scenario
  let finished := [StopBoundaryEvent.stop, .approval, .drained, .close].foldl step initial
  let writing := fun (state : StopBoundaryState) => if state.writes = 0 then [] else ["started"]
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

private def drainAndClose (s : StopBoundaryState) := step (step s .drained) .close

private def applyBoundary (s : StopBoundaryState) : Boundary → StopBoundaryState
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
  let mut s : StopBoundaryState := {}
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
