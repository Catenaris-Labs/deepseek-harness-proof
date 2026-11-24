import Unit16.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit16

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

/-- A human answer can release a pending manual review. -/
def sharedRefinement (policy : Policy) (c : ReviewedCall) (pending : c.phase = .waitingForHuman) : Smh.FnRefinement
    (fun allowed => Model.acceptedValue allowed ()) (fun a => decide ((step policy c (.answer a)).phase = .dispatchable)) where
  input := fun a => decide (a = .allow)
  output := Option.isSome
  agrees := by
    intro x
    cases x <;> simp [step, pending, Model.acceptedValue]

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
