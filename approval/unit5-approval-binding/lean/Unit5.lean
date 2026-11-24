import Model
import Lean.Data.Json

open Lean

namespace Unit5


inductive Placement | sameSession | differentSessions | sameCallId
  deriving FromJson

inductive ReplyCommand | approve | deny | cancel
  deriving DecidableEq

abbrev SdkDecision := Option Model.ReplyDecision

inductive Plan | approveThenCancel | denyThenCancel | cancelThenApprove | cancelThenDeny
  deriving FromJson

def Plan.event (plan : Plan) (second : Bool) : ReplyCommand :=
  match plan, second with
  | .approveThenCancel, false | .cancelThenApprove, true => .approve
  | .denyThenCancel, false | .cancelThenDeny, true => .deny
  | _, _ => .cancel

inductive ReplySchedule | aabb | abab | abba | baab | baba | bbaa
  deriving FromJson

def ReplySchedule.events : ReplySchedule → List (Model.ApprovalSlot × Bool) :=
  let a₁ := (Model.ApprovalSlot.a, false)
  let a₂ := (Model.ApprovalSlot.a, true)
  let b₁ := (Model.ApprovalSlot.b, false)
  let b₂ := (Model.ApprovalSlot.b, true)
  fun
    | .aabb => [a₁, a₂, b₁, b₂]
    | .abab => [a₁, b₁, a₂, b₂]
    | .abba => [a₁, b₁, b₂, a₂]
    | .baab => [b₁, a₁, a₂, b₂]
    | .baba => [b₁, a₁, b₂, a₂]
    | .bbaa => [b₁, b₂, a₁, a₂]

structure SdkApprovalInput where
  placement : Placement
  first : Model.ApprovalSlot
  planA : Plan
  planB : Plan
  schedule : ReplySchedule
  deriving FromJson

abbrev PendingApprovals := Model.ApprovalSlot → SdkDecision

def advance (status : SdkDecision) (event : ReplyCommand) : SdkDecision :=
  match status, event with
  | none, .approve => some .allowed
  | none, .deny => some .rejected
  | none, .cancel => some .cancelled
  | some decision, _ => some decision

def step (s : PendingApprovals) (action : Model.ApprovalSlot × ReplyCommand) : PendingApprovals :=
  fun slot => if slot = action.1 then advance (s slot) action.2 else s slot

def replay (s : PendingApprovals) : List (Model.ApprovalSlot × ReplyCommand) → List PendingApprovals
  | [] => [s]
  | action :: rest => s :: replay (step s action) rest

/-- One request's event has no effect on the other request. -/
theorem step_other (s : PendingApprovals) (slot target : Model.ApprovalSlot) (event : ReplyCommand) (h : slot ≠ target) :
    step s (target, event) slot = s slot := by
  simp [step, h]

/-- An event for a terminal request cannot change its outcome. -/
theorem step_terminal (s : PendingApprovals) (slot : Model.ApprovalSlot) (action : Model.ApprovalSlot × ReplyCommand)
    (h : s slot ≠ none) : step s action slot = s slot := by
  unfold step
  split
  · cases hs : s slot <;> cases action.2 <;> simp_all [advance]
  · rfl

/-- A terminal decision remains unchanged at every observation in a continuation. -/
theorem replay_terminal (s : PendingApprovals) (slot : Model.ApprovalSlot) (actions : List (Model.ApprovalSlot × ReplyCommand))
    (h : s slot ≠ none) :
    ∀ state ∈ replay s actions, state slot = s slot := by
  induction actions generalizing s with
  | nil => simp [replay]
  | cons action rest ih =>
    intro state hs
    simp only [replay, List.mem_cons] at hs
    rcases hs with rfl | hs
    · rfl
    · have stable := step_terminal s slot action h
      exact (ih (step s action) (by simpa only [stable] using h) state hs).trans stable

/-- Cancellation before a decision cannot be undone by any later events. -/
theorem cancelled_stays_cancelled (s : PendingApprovals) (slot : Model.ApprovalSlot) (actions : List (Model.ApprovalSlot × ReplyCommand))
    (h : s slot = none) :
    ∀ state ∈ replay (step s (slot, .cancel)) actions, state slot = some .cancelled := by
  have stopped : step s (slot, .cancel) slot = some .cancelled := by simp [step, h, advance]
  intro state hs
  exact (replay_terminal _ slot actions (by simp [stopped]) state hs).trans stopped

/-- Every new approval comes from an approve event for that exact slot. -/
theorem approval_origin (s : PendingApprovals) (slot : Model.ApprovalSlot) (action : Model.ApprovalSlot × ReplyCommand)
    (before : s slot ≠ some .allowed) (after : step s action slot = some .allowed) :
    action = (slot, .approve) := by
  rcases action with ⟨target, event⟩
  by_cases ht : slot = target
  · subst target
    cases hs : s slot <;> cases event <;> simp_all [step, advance]
  · exact False.elim (before (by simpa [step, ht] using after))

/-- Without its own grant, a request is never approved anywhere in the trace. -/
theorem replay_no_ungranted_approval (s : PendingApprovals) (slot : Model.ApprovalSlot) (actions : List (Model.ApprovalSlot × ReplyCommand))
    (before : s slot ≠ some .allowed) (noGrant : (slot, .approve) ∉ actions) :
    ∀ state ∈ replay s actions, state slot ≠ some .allowed := by
  induction actions generalizing s with
  | nil => simpa [replay] using before
  | cons action rest ih =>
    intro state hs
    simp only [replay, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact before
    · have stepDenied : step s action slot ≠ some .allowed := by
        intro approved
        have origin := approval_origin s slot action before approved
        exact noGrant (List.mem_cons.mpr (Or.inl origin.symm))
      exact ih (step s action) stepDenied (fun h => noGrant (List.mem_cons.mpr (Or.inr h))) state hs

structure SdkRequest extends Model.InvocationKey where
  toolName : String := "echo"
  deriving ToJson

def request (placement : Placement) : Model.ApprovalSlot → SdkRequest
  | .a => ⟨⟨⟨"session-a"⟩, ⟨"call-a"⟩⟩, "echo"⟩
  | .b => match placement with
    | .sameSession => ⟨⟨⟨"session-a"⟩, ⟨"call-b"⟩⟩, "echo"⟩
    | .differentSessions => ⟨⟨⟨"session-b"⟩, ⟨"call-b"⟩⟩, "echo"⟩
    | .sameCallId => ⟨⟨⟨"session-b"⟩, ⟨"call-a"⟩⟩, "echo"⟩

structure Execution extends Model.InvocationKey where
  marker : String
  deriving ToJson

structure SdkApprovalObservation where
  outcomes : List String
  result : String
  deriving ToJson

def observeCall : SdkDecision → SdkApprovalObservation
  | none => ⟨[], "pending"⟩
  | some .allowed => ⟨["allowed-once"], "ok"⟩
  | some .rejected => ⟨["rejected"], "APPROVAL_REJECTED"⟩
  | some .cancelled => ⟨["cancelled"], "ABORTED_BEFORE_DISPATCH"⟩

structure SdkSnapshot extends Model.ApprovalPair SdkApprovalObservation where
  executions : List Execution
  deriving ToJson

def marker : Model.ApprovalSlot → String
  | .a => "a"
  | .b => "b"

def snapshot (placement : Placement) (s : PendingApprovals) : SdkSnapshot :=
  let executions := [Model.ApprovalSlot.a, Model.ApprovalSlot.b].filterMap fun slot =>
    if s slot = some .allowed then
      let req := request placement slot
      some { sessionId := req.sessionId, callId := req.callId, marker := marker slot }
    else none
  ⟨⟨observeCall (s .a), observeCall (s .b)⟩, executions⟩

/-- An execution observation always identifies a call that has its own grant. -/
theorem execution_requires_approval (placement : Placement) (s : PendingApprovals) (execution : Execution)
    (h : execution ∈ (snapshot placement s).executions) :
    ∃ slot, s slot = some .allowed ∧ execution.marker = marker slot := by
  simp only [snapshot, List.mem_filterMap] at h
  obtain ⟨slot, _, member⟩ := h
  by_cases approved : s slot = some .allowed
  · simp [approved] at member
    exact ⟨slot, approved, by rw [← member]⟩
  · simp [approved] at member

structure SdkApprovalOutput where
  requests : List SdkRequest
  asks : List SdkRequest
  steps : List SdkSnapshot
  deriving ToJson

def semantics (i : SdkApprovalInput) : SdkApprovalOutput :=
  let req := request i.placement
  let start := match i.first with
    | .a => [req .a, req .b]
    | .b => [req .b, req .a]
  let actions := i.schedule.events.map fun (slot, second) =>
    let plan := match slot with
      | .a => i.planA
      | .b => i.planB
    (slot, plan.event second)
  ⟨start, [req .a, req .b], (replay (fun _ => none) actions).map (snapshot i.placement)⟩

private def replyEvent : Model.ReplyDecision → ReplyCommand
  | .allowed => .approve
  | .rejected => .deny
  | .cancelled => .cancel

private theorem statusOfAnswer (first : Option Model.ReplyDecision) (next : Model.ReplyDecision) :
    some (first.getD next) = advance first (replyEvent next) := by
  cases first with
  | none => cases next <;> rfl
  | some d => cases d <;> rfl

/-- Project a keyed journal onto two pending requests. Decisions for other
    sessions or calls are invisible, even when the call IDs are reused. -/
def sharedRefinement (a b : Model.InvocationKey) (distinct : a ≠ b) : Smh.Refinement
    Model.approvals (Smh.Machine.mk (fun _ => (none : SdkDecision)) step) where
  state s slot := s (match slot with | .a => a | .b => b)
  event e := if e.key = a then some (.a, replyEvent e.decision)
    else if e.key = b then some (.b, replyEvent e.decision) else none
  init := rfl
  step s e := by
    funext slot
    by_cases ha : e.key = a
    · cases slot <;> simp [Model.approvals, step, ha, distinct.symm, statusOfAnswer]
    · by_cases hb : e.key = b
      · cases slot <;> simp [Model.approvals, step, hb, distinct, Ne.symm distinct, statusOfAnswer]
      · cases slot <;> simp [Model.approvals, ha, hb, Ne.symm ha, Ne.symm hb]

/-- Hiding the queue and children, then selecting two keys, preserves every
    settlement. A system stop appears as cancellation on the selected key. -/
def systemRefinement (steered ordinary : List α) (a b : Model.InvocationKey) (distinct : a ≠ b) :
    Smh.Refinement (Model.system (Model.initialSystem steered ordinary))
      (Smh.Machine.mk (fun _ => (none : SdkDecision)) step) :=
  (Model.approvalProjection steered ordinary).trans (sharedRefinement a b distinct)

def routedApprovalRefinement (scope : Model.JournalScope) (initial : {h // scope.ready h})
    (pending : (scope.view initial.val).decisions = Model.approvals.init)
    (a b : Model.InvocationKey) (distinct : a ≠ b) :
    Smh.Refinement (Model.scopedHost scope initial) (Smh.Machine.mk (fun _ => (none : SdkDecision)) step) :=
  (Model.journalApprovals scope initial pending).trans (sharedRefinement a b distinct)

theorem decisionAtMixed (id : Model.ApprovalId) :
    Model.directorySlice.Tracks (fun s => (s.asks id).bind Model.ApprovalRecord.decision) :=
  Model.directorySlice.tracks _ (fun _ => rfl)

def answerInputs (id : Model.ApprovalId) : Smh.Refinement
    (Model.sessionProtocol {} (Model.SessionOp.answer id))
    (⟨none,fun (s : Option SdkDecision) cmd => s.map (advance · cmd)⟩ : Smh.Machine _ ReplyCommand) where
  state s := (s.asks id).map Model.ApprovalRecord.decision
  event d := some (replyEvent d)
  init := rfl
  step s d := by
    cases h : s.asks id with
    | none => simp [Model.sessionProtocol,Model.sessionStep,Model.putAt,h]
    | some row => simp [Model.sessionProtocol,Model.sessionStep,Model.putAt,h,statusOfAnswer]

theorem answerInputsMixed (id : Model.ApprovalId) :
    Model.directorySlice.Tracks ((answerInputs id).state) :=
  Model.directorySlice.tracks _ (fun _ => rfl)

private def answerDecoder (id : Model.ApprovalId) : Model.DecoderFor (answerInputs id) where
  read | .answer ticket d => if ticket = id then some d else none | _ => none
  sound := by intro e x h; split at h <;> simp_all <;> grind
  covers x := by simp

def answerExecution (sid : Model.SessionId) (id : Model.ApprovalId) : Smh.Refinement Model.hostJournal
    (Model.protocolExecution Model.directorySlice (answerInputs id) (answerDecoder id)) :=
  (Model.journalProjection sid).trans (Model.protocolExecutionProjection Model.directorySlice (answerInputs id)
    (Model.directorySlice.tracks _ (fun _ => rfl)) (answerDecoder id))

theorem sharedRefinementInHost (a b : Model.InvocationKey) (distinct : a ≠ b) :
    Model.HostSubstitution (sharedRefinement a b distinct) :=
  Model.substituteInHost _

theorem systemRefinementInHost (steered ordinary : List α) (a b : Model.InvocationKey) (distinct : a ≠ b) :
    Model.HostSubstitution (systemRefinement steered ordinary a b distinct) :=
  Model.substituteInHost _

theorem answerInputsInHost (sid : Model.SessionId) (id : Model.ApprovalId) :
    Model.HostReplayLaw (answerExecution sid id) :=
  Model.replayInHost _

end Unit5
