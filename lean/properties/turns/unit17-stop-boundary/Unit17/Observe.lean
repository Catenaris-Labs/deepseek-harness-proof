import Unit17.Model

/-! The semantic model's prediction of the Web stop observation for one scenario: the
checkpoints of `traceSteps` along the scenario's plan, and the final facts `judge`
accepts, built from the same `setup` and `step`. -/

open Lean

namespace Unit17

structure ObserveInput where
  scenario : TurnStopScenario
  deriving FromJson

def plan : TurnStopScenario → List Boundary
  | .pendingApproval => [.prefixShown, .request, .stopAndClose, .lateReply]
  | .beforeDispatch => [.prefixShown, .request, .allow, .stopHeld, .lateReply, .releaseWrapper]
  | .running => [.prefixShown, .request, .allow, .dispatchWrite, .stopAndClose, .lateReply]
  | .lateText => [.prefixShown, .stopHeld, .lateText]
  | .lateTool => [.prefixShown, .stopHeld, .lateTool]

def observe (i : ObserveInput) : Json :=
  let scenario := i.scenario
  let initial := setup scenario
  let finished := [StopBoundaryEvent.stop, .approval, .drained, .close].foldl step initial
  let writing := fun (state : StopBoundaryState) => if state.writes = 0 then ([] : List String) else ["started"]
  let modelCase := decide (scenario = .lateText ∨ scenario = .lateTool)
  let lateModel : Option String :=
    if scenario = .lateText then some "text" else if scenario = .lateTool then some "tool" else none
  Json.mkObj [
    ("steps", toJson (traceSteps (plan scenario))),
    ("beforeApproval", toJson (approvalLog initial.approval)),
    ("afterApproval", toJson (approvalLog finished.approval)),
    ("baselineBefore", toJson ["baseline"]), ("baselineAfter", toJson ["baseline"]),
    ("targetBefore", toJson (writing initial)), ("targetAfter", toJson (writing finished)),
    ("followerWrites", toJson (0 : Nat)),
    ("toolCode", toJson (resultCode finished.tool)),
    ("followerCode", toJson (if modelCase then none else some "ABORTED_BEFORE_DISPATCH")),
    ("processGone", toJson (if scenario = .running then some true else none)),
    ("lateApprovalDelivered", toJson (!modelCase)),
    ("lateModelAttempt", toJson lateModel),
    ("interrupted", toJson modelCase),
    ("visibleBefore", toJson true), ("visibleAfter", toJson true), ("visibleAfterReload", toJson true),
    ("assistantText", toJson finished.text),
    ("modelCalls", toJson (2 : Nat)), ("stopAccepted", toJson true),
    ("endKind", toJson "aborted"), ("endCause", toJson "user"), ("endings", toJson finished.endings)]

end Unit17
