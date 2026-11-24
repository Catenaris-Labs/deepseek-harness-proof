import Unit5.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit5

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
