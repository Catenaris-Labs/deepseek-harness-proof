import Unit23.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit23

def mayDispatch (activeHost : Nat) (approval : HostApproval) : Prop :=
  approval.host = activeHost ∧ approval.status = some (.decided .allowed)

theorem interrupted_pending_is_cancelled (approval : HostApproval) (pending : approval.status = none) :
    (close approval).status = some (.decided .cancelled) := by simp [close, pending]

theorem existing_decision_is_preserved (approval : HostApproval) (closed : approval.status ≠ none) :
    close approval = approval := by simp [close, closed]

theorem recovery_is_idempotent (approval : HostApproval) : close (close approval) = close approval := by
  by_cases h : approval.status = none <;> simp [close, h]

theorem delivery_cannot_reopen_a_cancelled_approval
    (approval : HostApproval) (answer : Answer) (cancelled : approval.status = some (.decided .cancelled)) :
    deliver approval answer = approval := by simp [deliver, cancelled]

theorem old_host_reply_does_not_settle_new_request
    (approval : HostApproval) (answer : Answer) (different : approval.host ≠ answer.host) :
    deliver approval answer = approval := by simp [deliver, different]

theorem old_stream_reply_does_not_settle_new_request
    (approval : HostApproval) (answer : Answer) (different : approval.stream ≠ answer.stream) :
    deliver approval answer = approval := by simp [deliver, different]

theorem reply_does_not_settle_another_request
    (approval : HostApproval) (answer : Answer) (different : approval.id ≠ answer.id) :
    deliver approval answer = approval := by simp [deliver, different]

theorem cancelled_approval_never_authorizes_dispatch (activeHost : Nat) (approval : HostApproval)
    (cancelled : approval.status = some (.decided .cancelled)) : ¬ mayDispatch activeHost approval := by
  simp [mayDispatch, cancelled]

theorem retired_host_grant_never_authorizes_dispatch (activeHost : Nat) (approval : HostApproval)
    (different : approval.host ≠ activeHost) : ¬ mayDispatch activeHost approval := by
  simp [mayDispatch, different]

theorem new_matching_allow_authorizes_dispatch (approval : HostApproval) (pending : approval.status = none) :
    mayDispatch approval.host (deliver approval ⟨approval.host, approval.stream, approval.id, true⟩) := by
  simp [deliver, mayDispatch, pending]

theorem missing_audit_decision_is_appended_once_with_the_original_id
    (id : Model.ApprovalId) (log : List AuditEvent) (hasAsk : asked id log = true)
    (missing : decisionFor id log = []) :
    closeAudit id log = log ++ [.decided id (.decided .cancelled)] ∧
    decisionFor id (closeAudit id log) = [.decided .cancelled] := by
  have repair : closeAudit id log = log ++ [.decided id (.decided .cancelled)] := by
    simp [closeAudit, hasAsk, missing]
  have appended : decisionFor id (log ++ [.decided id (.decided .cancelled)]) = decisionFor id log ++ [.decided .cancelled] := by
    simp [decisionFor, List.filterMap_append]
  exact ⟨repair, by rw [repair, appended, missing]; rfl⟩

theorem durable_audit_decision_is_left_intact
    (id : Model.ApprovalId) (log : List AuditEvent) (decided : decisionFor id log ≠ []) :
    closeAudit id log = log := by
  cases hasDecision : decisionFor id log with
  | nil => exact (decided hasDecision).elim
  | cons status rest => simp [closeAudit, hasDecision]

theorem closing_one_approval_preserves_every_other_ids_decisions
    (id other : Model.ApprovalId) (log : List AuditEvent) (different : id ≠ other) :
    decisionFor other (closeAudit id log) = decisionFor other log := by
  unfold closeAudit
  split <;> simp [decisionFor, List.filterMap_append, different]

theorem repeated_restart_does_not_append_another_audit_decision (id : Model.ApprovalId) (log : List AuditEvent) :
    closeAudit id (closeAudit id log) = closeAudit id log := by
  by_cases missing : decisionFor id log = []
  · cases hasAsk : asked id log with
    | false =>
      have same : closeAudit id log = log := by simp [closeAudit, hasAsk]
      exact congrArg (closeAudit id) same
    | true =>
      apply durable_audit_decision_is_left_intact
      rw [(missing_audit_decision_is_appended_once_with_the_original_id id log hasAsk missing).2]
      simp
  · exact congrArg (closeAudit id) (durable_audit_decision_is_left_intact id log missing)

private theorem asked_after_close (target id : Model.ApprovalId) (log : List AuditEvent) :
    asked target (closeAudit id log) = asked target log := by
  unfold closeAudit
  split <;> simp [asked, List.any_append]

theorem settleAsks_decisions (ids : List Model.ApprovalId) (log : List AuditEvent) (id : Model.ApprovalId) :
    decisionFor id (settleAsks ids log) =
      if id ∈ ids ∧ asked id log ∧ decisionFor id log = [] then [.decided .cancelled] else decisionFor id log := by
  induction ids generalizing log with
  | nil => simp [settleAsks]
  | cons x xs ih =>
    change decisionFor id (settleAsks xs (closeAudit x log)) = _
    rw [ih, asked_after_close]
    by_cases eq : x = id
    · subst x
      by_cases missing : decisionFor id log = []
      · cases h : asked id log with
        | false => simp [closeAudit, h, missing]
        | true =>
          rw [(missing_audit_decision_is_appended_once_with_the_original_id id log h missing).2]
          simp [missing]
      · simp [durable_audit_decision_is_left_intact id log missing, missing]
    · rw [closing_one_approval_preserves_every_other_ids_decisions x id log eq]
      simp [Ne.symm eq]

theorem restart_resolves_each_pending_ask (log : List AuditEvent) (id : Model.ApprovalId)
    (present : AuditEvent.asked id ∈ log) (pending : decisionFor id log = []) :
    decisionFor id (restartAudit false log) = [] ∧
    decisionFor id (restartAudit true log) = [.decided .cancelled] := by
  have seen : asked id log = true := List.any_eq_true.mpr ⟨_, present, by simp⟩
  exact ⟨pending, by simp [restartAudit, settleAsks_decisions, List.mem_filterMap, seen, pending];
                     exact ⟨_, present, rfl⟩⟩

/-- Closing a host cancels pending approvals and preserves existing decisions. -/
def sharedRefinement : Smh.FnRefinement
    (fun p => Model.terminalChoice (decide (p = none)) p (some (.decided .cancelled) : JournalDecision)) (fun a => (close a).status) where
  input := HostApproval.status
  output := id
  agrees := by
    intro x
    by_cases h : x.status = none <;> simp [close, Model.terminalChoice, h]

def coldDeliveryRefinement (s : Model.SessionState) (id : Model.ApprovalId) (host : Nat) (stream : String) :
    Smh.Refinement (Model.sessionProtocol s (auditInput id))
      (deliveryMachine (auditWindow s id host stream) id host stream) where
  state x := auditWindow x id host stream
  event := some
  init := rfl
  step x e := by
    cases h : x.asks id with
    | none => cases e <;> simp [Model.sessionProtocol, auditInput, Model.sessionStep, auditWindow,
                                deliveryMachine, Model.putAt, h]
    | some a =>
      cases a with | mk owner decision =>
        cases decision <;> cases e <;>
          simp [Model.sessionProtocol, auditInput, Model.sessionStep, auditWindow, deliveryMachine,
                Model.putAt, Model.closeApproval, close, deliver, h] <;> split <;> rfl

theorem coldDeliveryRefinementMixed (s : Model.SessionState) (id : Model.ApprovalId) (host : Nat) (stream : String) :
    Model.directorySlice.Tracks ((coldDeliveryRefinement s id host stream).state) :=
  Model.directorySlice.tracks _ (fun _ => rfl)

private def coldDeliveryRefinementDecoder (s : Model.SessionState) (id : Model.ApprovalId) (host : Nat) (stream : String) : Model.DecoderFor (coldDeliveryRefinement s id host stream) where
  read
    | .restart => some .restart
    | .answer asked .allowed => if asked = id then some (.reply true) else none
    | .answer asked .rejected => if asked = id then some (.reply false) else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all [auditInput] <;> grind
  covers := by intro x; cases x <;> simp [auditInput] <;> grind

def coldDeliveryRefinementExecution (s : Model.SessionState) (id : Model.ApprovalId) (host : Nat) (stream : String) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution Model.directorySlice (coldDeliveryRefinement s id host stream) (coldDeliveryRefinementDecoder s id host stream)) :=
  Model.protocolExecutionProjection Model.directorySlice (coldDeliveryRefinement s id host stream) (coldDeliveryRefinementMixed s id host stream) (coldDeliveryRefinementDecoder s id host stream)

theorem coldDeliveryRefinementInHost (s : Model.SessionState) (id : Model.ApprovalId) (host : Nat) (stream : String) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (coldDeliveryRefinementExecution s id host stream)) :=
  Model.replayInHost _

end Unit23
