import Model
import Lean.Data.Json


/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Unit16

inductive Fault | timeout | provider | invalidOutput
  deriving DecidableEq

inductive Review | allowed | denied | failed (fault : Fault)
  deriving DecidableEq

inductive Policy | ask | never
  deriving DecidableEq

inductive Answer | allow | deny
  deriving DecidableEq

inductive ReviewPhase
  | reviewing | waitingForHuman | dispatchable | completed
  | reviewFailed (fault : Fault) | reviewerDenied | humanDenied
  deriving DecidableEq

structure ReviewedCall where
  phase : ReviewPhase := .reviewing
  writes : Nat := 0
  deriving DecidableEq

inductive ReviewAction
  | review (decision : Review)
  | answer (answer : Answer)
  | dispatch

def step (policy : Policy) (call : ReviewedCall) (action : ReviewAction) : ReviewedCall :=
  match call.phase, action with
  | .reviewing, .review (.failed fault) => { call with phase := .reviewFailed fault }
  | .reviewing, .review .denied =>
    { call with phase := if policy = .ask then .waitingForHuman else .reviewerDenied }
  | .reviewing, .review .allowed => { call with phase := .dispatchable }
  | .waitingForHuman, .answer .allow => { call with phase := .dispatchable }
  | .waitingForHuman, .answer .deny => { call with phase := .humanDenied }
  | .dispatchable, .dispatch => ⟨.completed, call.writes + 1⟩
  | _, _ => call

inductive ReviewCallSlot | first | next

abbrev ReviewCalls := ReviewCallSlot → ReviewedCall

def atCall (policy : Policy) (turn : ReviewCalls) (slot : ReviewCallSlot) (action : ReviewAction) : ReviewCalls :=
  fun key => match slot, key with
  | .first, .first | .next, .next => step policy (turn key) action
  | _, _ => turn key

inductive ReviewFailureScenario | timeout | provider | malformed | invalidProtocol | manualAllow | manualDeny
  deriving FromJson

def stimulus : ReviewFailureScenario → Review × Option Answer
  | .timeout => (.failed .timeout, none)
  | .provider => (.failed .provider, none)
  | .malformed | .invalidProtocol => (.failed .invalidOutput, none)
  | .manualAllow => (.denied, some .allow)
  | .manualDeny => (.denied, some .deny)

structure CallObservation where
  writes : Nat
  approvalAsked : Nat
  approvalOutcomes : List Model.ApprovalOutcomeText
  errorCode : Option String
  failed : Model.ToolResultFailed
  deriving FromJson, DecidableEq

structure ReviewFailureOutput where
  reviewed : List String
  firstWritesBeforeReview : Nat
  approvalBeforeReview : Nat
  firstWritesBeforeAnswer : Option Nat
  nextWritesBeforeReview : Nat
  nextApprovalBeforeReview : Nat
  first : CallObservation
  next : CallObservation
  deriving FromJson

def judge (scenario : ReviewFailureScenario) (out : ReviewFailureOutput) : Option String := do
  let (verdict, human) := stimulus scenario
  let reviewed := step .ask {} (.review verdict)
  let answered := human.map (fun answer => step .ask reviewed (.answer answer)) |>.getD reviewed
  let settled := step .ask answered .dispatch
  let next := step .ask (step .ask {} (.review .allowed)) .dispatch
  let code := match settled.phase with
    | .reviewFailed _ => some "AUTO_REVIEW_FAILED"
    | .humanDenied => some "APPROVAL_REJECTED"
    | _ => none
  let expectedAnswers := human.toList.map fun
    | .allow => "allowed-once"
    | .deny => "rejected"
  let needsHuman := reviewed.phase = .waitingForHuman
  if out.firstWritesBeforeReview != 0 || out.approvalBeforeReview != 0 then
    return "the first tool ran or requested human approval before its own review settled"
  if out.firstWritesBeforeAnswer != (if needsHuman then some reviewed.writes else none) then
    return "a valid denial did not wait for its own human approval"
  if out.first != ⟨settled.writes, if needsHuman then 1 else 0, expectedAnswers, code, code.isSome⟩ then
    return "the first call's result, approvals, or file effects did not match its review"
  if out.reviewed != ["first", "next"] || out.nextWritesBeforeReview != 0 || out.nextApprovalBeforeReview != 0
      || out.next != ⟨next.writes, 0, [], none, false⟩ then
    return "the subsequent call failed to undergo an independent review or ran before it was approved"
  none

inductive ReviewFailureEvent | never | denyA | denyB | timeoutA | providerA | malformedA | protocolA | humanAllowA | humanDenyA | humanAllowB
  deriving FromJson

abbrev ReviewFailureEventStep := Model.ReviewWebStep (ReviewCallSlot) ReviewFailureEvent

instance : FromJson ReviewFailureEventStep := ⟨Model.decodeReviewStep [("A", .first), ("B", .next)]⟩

private def observedCall (call : ReviewedCall) (started : Bool) : Json :=
  let status := if !started then "idle" else match call.phase with
    | .reviewing => "review" | .waitingForHuman => "human" | .completed => "ok"
    | .reviewFailed _ => "AUTO_REVIEW_FAILED" | .reviewerDenied => "AUTO_REVIEW_DENIED"
    | .humanDenied => "APPROVAL_REJECTED" | .dispatchable => "ready"
  toJson status

def traceSteps (ops : List ReviewFailureEventStep) : List Json := Id.run do
  let mut policy := Policy.ask
  let mut calls : ReviewCalls := fun _ => {}
  let mut reviewed : List String := []
  let mut results : List String := []
  let mut asks : List String := []
  let mut answers : List (String × String) := []
  let mut rows := #[]
  for op in ops do
    let slot := match op with
      | .start slot | .allow slot => slot
      | .other .denyB | .other .humanAllowB => ReviewCallSlot.next
      | _ => ReviewCallSlot.first
    let label := match slot with | .first => "A" | .next => "B"
    let action : Option ReviewAction := match op with
      | .allow _ => some (.review .allowed)
      | .other .denyA | .other .denyB => some (.review .denied)
      | .other .timeoutA => some (.review (.failed .timeout))
      | .other .providerA => some (.review (.failed .provider))
      | .other .malformedA | .other .protocolA => some (.review (.failed .invalidOutput))
      | .other .humanAllowA | .other .humanAllowB => some (.answer .allow)
      | .other .humanDenyA => some (.answer .deny)
      | _ => none
    match op with
    | .other .never => policy := .never
    | .start _ => reviewed := reviewed ++ [label]
    | _ => pure ()
    if let some a := action then
      let prior := (calls slot).phase
      calls := atCall policy calls slot a
      if prior = .reviewing && (calls slot).phase = .waitingForHuman then asks := asks ++ [label]
      if prior = .waitingForHuman then
        match a with
        | .answer c => answers := answers ++ [(label, if c = .allow then "allowed-once" else "rejected")]
        | _ => pure ()
      calls := atCall policy calls slot .dispatch
      if prior = .reviewing ∨ prior = .waitingForHuman then
        match (calls slot).phase with
        | .completed | .reviewFailed _ | .humanDenied | .reviewerDenied => results := results ++ [label]
        | _ => pure ()
    rows := rows.push <| Json.mkObj [("policy", toJson (if policy = .ask then "ask" else "never")),
      ("slots", Json.arr #[observedCall (calls .first) (reviewed.contains "A"), observedCall (calls .next) (reviewed.contains "B")]),
      ("effects", toJson [(calls .first).writes, (calls .next).writes]), ("reviewed", toJson reviewed),
      ("asked", toJson asks), ("answers", toJson answers), ("results", toJson results)]
  return rows.toList

def browserStages (scenario : ReviewFailureScenario) : List Json :=
  let (decision,human) := stimulus scenario
  let reviewed := step .ask {} (.review decision)
  let settled := step .ask (human.map (step .ask reviewed ∘ ReviewAction.answer) |>.getD reviewed) .dispatch
  let row := fun (first next : ReviewedCall) (finished : Nat) =>
    Json.mkObj [("writes",toJson [first.writes,next.writes]),
      ("card",toJson (decide (first.phase = .waitingForHuman))),("results",toJson finished)]
  [row {} {} 0] ++ (if human.isSome then [row reviewed {} 0] else []) ++
    [row settled {} 1, row settled (step .ask (step .ask {} (.review .allowed)) .dispatch) 2]

def dispatchPhase : ReviewPhase → Model.DispatchPhase
  | .reviewing => .review | .waitingForHuman => .human | .dispatchable => .ready
  | .completed => .executed | _ => .closed

def dispatchEvent : ReviewAction → Model.DispatchOp
  | .review .allowed => .allowReview | .review .denied => .denyReview | .review (.failed _) => .failReview
  | .answer .allow => .human true | .answer .deny => .human false | .dispatch => .dispatch

end Unit16
