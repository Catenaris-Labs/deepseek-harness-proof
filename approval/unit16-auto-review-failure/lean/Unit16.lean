import Model
import Lean.Data.Json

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

theorem technical_failure_never_asks_or_dispatches (policy : Policy) (fault : Fault) :
    step policy {} (.review (.failed fault)) = ⟨.reviewFailed fault, 0⟩ := by
  rfl

theorem failed_call_ignores_later_actions (policy : Policy) (actions : List ReviewAction) (fault : Fault) :
    actions.foldl (step policy) ⟨.reviewFailed fault, 0⟩ = ⟨.reviewFailed fault, 0⟩ := by
  induction actions with
  | nil => rfl
  | cons action rest ih => cases action <;> simpa [List.foldl_cons, step] using ih

theorem denial_under_ask_requires_human :
    step .ask (step .ask {} (.review .denied)) .dispatch = ⟨.waitingForHuman, 0⟩ := by
  rfl

theorem denial_under_never_does_not_ask :
    step .never {} (.review .denied) = ⟨.reviewerDenied, 0⟩ := by
  rfl

theorem human_grant_allows_exactly_one_dispatch :
    [ReviewAction.review .denied, .answer .allow, .dispatch, .dispatch].foldl (step .ask) {} =
      ⟨.completed, 1⟩ := by
  rfl

theorem human_denial_is_final (policy : Policy) (actions : List ReviewAction) :
    actions.foldl (step policy) (step policy ⟨.waitingForHuman, 0⟩ (.answer .deny)) =
      ⟨.humanDenied, 0⟩ := by
  change actions.foldl (step policy) ⟨.humanDenied, 0⟩ = ⟨.humanDenied, 0⟩
  induction actions with
  | nil => rfl
  | cons action rest ih => cases action <;> simpa [List.foldl_cons, step] using ih

def consistent (call : ReviewedCall) : Prop :=
  call.writes = if call.phase = .completed then 1 else 0

theorem step_preserves_write_count (policy : Policy) (call : ReviewedCall) (action : ReviewAction)
    (valid : consistent call) : consistent (step policy call action) := by
  cases call with
  | mk phase writes =>
    cases action with
    | review decision => cases policy <;> cases phase <;> cases decision <;> simp_all [consistent, step]
    | answer answer => cases phase <;> cases answer <;> simp_all [consistent, step]
    | dispatch => cases phase <;> simp_all [consistent, step]

theorem arbitrary_actions_execute_at_most_once (policy : Policy) (actions : List ReviewAction)
    (call : ReviewedCall) (valid : consistent call) :
    (actions.foldl (step policy) call).writes ≤ 1 := by
  induction actions generalizing call with
  | nil =>
    change call.writes ≤ 1
    unfold consistent at valid
    split at valid <;> omega
  | cons action rest ih => exact ih (step policy call action) (step_preserves_write_count policy call action valid)

inductive ReviewCallSlot | first | next

abbrev ReviewCalls := ReviewCallSlot → ReviewedCall

def atCall (policy : Policy) (turn : ReviewCalls) (slot : ReviewCallSlot) (action : ReviewAction) : ReviewCalls :=
  fun key => match slot, key with
  | .first, .first | .next, .next => step policy (turn key) action
  | _, _ => turn key

theorem decisions_do_not_cross_calls (policy : Policy) (turn : ReviewCalls) (action : ReviewAction) :
    atCall policy turn .first action .next = turn .next ∧
    atCall policy turn .next action .first = turn .first := by
  exact ⟨rfl, rfl⟩

theorem failed_call_leaves_later_review_and_dispatch_available (fault : Fault) :
    let turn : ReviewCalls := fun _ => {}
    let afterFault := atCall .ask turn .first (.review (.failed fault))
    let afterReview := atCall .ask afterFault .next (.review .allowed)
    let afterDispatch := atCall .ask afterReview .next .dispatch
    afterDispatch .first = ⟨.reviewFailed fault, 0⟩ ∧
    afterFault .next = ⟨.reviewing, 0⟩ ∧
    afterDispatch .next = ⟨.completed, 1⟩ := by
  exact ⟨rfl, rfl, rfl⟩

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

/-- A human answer can release a pending manual review. -/
def sharedRefinement (policy : Policy) (c : ReviewedCall) (pending : c.phase = .waitingForHuman) : Smh.FnRefinement
    (fun allowed => Model.acceptedValue allowed ()) (fun a => decide ((step policy c (.answer a)).phase = .dispatchable)) where
  input := fun a => decide (a = .allow)
  output := Option.isSome
  agrees := by
    intro x
    cases x <;> simp [step, pending, Model.acceptedValue]

def dispatchPhase : ReviewPhase → Model.DispatchPhase
  | .reviewing => .review | .waitingForHuman => .human | .dispatchable => .ready
  | .completed => .executed | _ => .closed

def dispatchEvent : ReviewAction → Model.DispatchOp
  | .review .allowed => .allowReview | .review .denied => .denyReview | .review (.failed _) => .failReview
  | .answer .allow => .human true | .answer .deny => .human false | .dispatch => .dispatch

def dispatchRefinement (p : Policy) : Smh.Refinement
    (⟨{},step p⟩ : Smh.Machine ReviewedCall ReviewAction) (Model.reviewedDispatch (decide (p = .ask))) where
  state c := dispatchPhase c.phase
  event e := some (dispatchEvent e)
  init := rfl
  step c e := by
    obtain ⟨phase,writes⟩ := c
    cases e with
    | review d => cases d <;> cases phase <;> cases p <;> rfl
    | answer d => cases d <;> cases phase <;> rfl
    | dispatch => cases phase <;> rfl

def sessionField (k : Model.CardOccurrence) : Smh.Refinement
    (Model.inFlightProtocol k {} Model.SurfaceOp.reviewResult) (Model.reviewedDispatch true) :=
  Model.reviewProjection k

theorem session_matches_component (k : Model.CardOccurrence)  (events : List (ReviewAction)) :
    let r := dispatchRefinement .ask
    let inputs := events.filterMap r.event
    r.state ((⟨{},step .ask⟩ : Smh.Machine ReviewedCall _).run events) = (sessionField k).state
      ((Model.inFlightProtocol k {} Model.SurfaceOp.reviewResult).run inputs) := by
  apply Model.same_protocol_trace (dispatchRefinement .ask) (sessionField k)
  simp [sessionField,Model.reviewProjection]

theorem sessionFieldMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks (Model.whenLive k (sessionField k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

private def sessionFieldDecoder (k : Model.CardOccurrence) : Model.LiveDecoderFor (sessionField k) where
  read
    | .signal j (.reviewResult val) => if j = k then some val else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; simp

def sessionFieldExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine
    (Model.liveExecution k (Model.surfaceSlice k) (sessionField k) (sessionFieldDecoder k)) :=
  Model.liveExecutionProjection k (Model.surfaceSlice k) (sessionField k) (sessionFieldMixed k) (sessionFieldDecoder k)

theorem dispatchRefinementInHost (p : Policy) :
    Model.HostSubstitution (dispatchRefinement p) :=
  Model.substituteInHost _

theorem sessionFieldInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionFieldExecution k)) :=
  Model.replayInHost _

end Unit16
