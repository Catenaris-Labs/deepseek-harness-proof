import Unit23.Proofs

/-! The rules of `spec/approval/unit23-approval-host-crash.md` as theorems about the model.

Answers are `deliver`; dispatch is `mayDispatch`; the audit repair at cold recovery is
`restartAudit repair`, with `repair := false` for the original `2e39e70` and `true` for the
fork `254a15c` (the `fixed` variant). Where the original breaks a rule the theorem is its
negation with the counterexample, a single durable ask without a decision, which the
component comparison `--decisions` reproduces on the real recovery. -/

open Lean

namespace Unit23.Spec

/-- A1: a durable ask without a decision is closed once, `cancelled`, with its own ID;
recorded decisions are kept; another recovery appends nothing. -/
def A1 (repair : Bool) : Prop :=
  ∀ (log : List AuditEvent) (id : Model.ApprovalId), AuditEvent.asked id ∈ log → decisionFor id log = [] →
    decisionFor id (restartAudit repair log) = [.decided .cancelled]

theorem a1_fixed : A1 true := fun log id present pending =>
  (restart_resolves_each_pending_ask log id present pending).2

/-- A1 fails on the original (issue 6): the ask stays without a decision. -/
theorem a1_original_fails : ¬ A1 false := by
  intro h
  have := h [.asked ⟨"old-id"⟩] ⟨"old-id"⟩ (by simp) rfl
  simp [restartAudit, decisionFor] at this

theorem a1_original_open (log : List AuditEvent) (id : Model.ApprovalId)
    (present : AuditEvent.asked id ∈ log) (pending : decisionFor id log = []) :
    decisionFor id (restartAudit false log) = [] :=
  (restart_resolves_each_pending_ask log id present pending).1

theorem a1_kept (id : Model.ApprovalId) (log : List AuditEvent) (decided : decisionFor id log ≠ []) :
    closeAudit id log = log := durable_audit_decision_is_left_intact id log decided

theorem a1_once (id : Model.ApprovalId) (log : List AuditEvent) :
    closeAudit id (closeAudit id log) = closeAudit id log :=
  repeated_restart_does_not_append_another_audit_decision id log

/-- A2: an answer from the old window settles nothing on another Host, stream or approval,
cannot reopen a cancelled approval, and nothing but a current allow authorizes dispatch. -/
theorem a2_stale (approval : HostApproval) (answer : Answer)
    (other : approval.host ≠ answer.host ∨ approval.stream ≠ answer.stream ∨ approval.id ≠ answer.id) :
    deliver approval answer = approval := by
  rcases other with h | h | h
  · exact old_host_reply_does_not_settle_new_request approval answer h
  · exact old_stream_reply_does_not_settle_new_request approval answer h
  · exact reply_does_not_settle_another_request approval answer h

theorem a2_cancelled (approval : HostApproval) (answer : Answer) (activeHost : Nat)
    (c : approval.status = some (.decided .cancelled)) :
    deliver approval answer = approval ∧ ¬ mayDispatch activeHost approval :=
  ⟨delivery_cannot_reopen_a_cancelled_approval approval answer c, cancelled_approval_never_authorizes_dispatch activeHost approval c⟩

theorem a2_retired (activeHost : Nat) (approval : HostApproval) (h : approval.host ≠ activeHost) :
    ¬ mayDispatch activeHost approval := retired_host_grant_never_authorizes_dispatch activeHost approval h

/-- A3: a new Turn's own approval is allowed by its own answer. -/
theorem a3_fresh (approval : HostApproval) (pending : approval.status = none) :
    mayDispatch approval.host (deliver approval ⟨approval.host, approval.stream, approval.id, true⟩) :=
  new_matching_allow_authorizes_dispatch approval pending

/-- The component view: recovery's appended decisions for one durable ask. -/
theorem decisions_fixed : recoveredDecisionsFor true [⟨⟨"old-id"⟩, none⟩] = [(⟨"old-id"⟩, "cancelled")] := by decide
theorem decisions_original : recoveredDecisionsFor false [⟨⟨"old-id"⟩, none⟩] = [] := by decide

end Unit23.Spec
