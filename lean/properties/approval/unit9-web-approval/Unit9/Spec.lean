import Unit9.Proofs

/-! The rules of `spec/approval/unit9-web-approval.md` as theorems about the model.

`ApprovalPanel` is the Web approval state; `answer`, `dispatch`, `disconnect` and
`reconnect` its transitions. The original `2e39e70` and the fork `254a15c` agree on this
unit: its comparison shows no difference and no judge rejection on either. -/

open Lean

namespace Unit9.Spec

/-- W1: a pending request cannot be hidden, and every shown request is actionable. -/
theorem w1_actionable (s : ApprovalPanel) (call : Model.ApprovalSlot) (ready : actionable s call)
    (visible : List Model.ApprovalSlot) (fits : visibleFits s visible = true) (other : Model.ApprovalSlot) (shown : other ∈ visible) :
    visibleFits s [] = false ∧ actionable s other :=
  ⟨pending_cannot_be_hidden s call ready, shown_request_is_actionable s visible other fits shown⟩

/-- W2: an answer decides only its own call, once; only an allowed call runs, and a
rejected call stays closed. -/
theorem w2_binding (s : ApprovalPanel) (selected other : Model.ApprovalSlot) (allow : Bool) (different : other ≠ selected) :
    (answer s selected allow).status other = s.status other := answer_is_local s selected other allow different

theorem w2_once (s : ApprovalPanel) (call : Model.ApprovalSlot) (allow : Bool) (settled : s.status call ≠ .pending) :
    answer s call allow = s := settled_cannot_be_answered_twice s call allow settled

theorem w2_only_allowed (s : ApprovalPanel) (call : Model.ApprovalSlot) (before : s.status call ≠ .executed)
    (ran : (dispatch s call).status call = .executed) : s.status call = .allowed :=
  no_new_execution_without_approval s call before ran

theorem w2_rejected (s : ApprovalPanel) (c : Model.ApprovalSlot) (events : List ApprovalPanelEvent) (rejected : s.status c = .rejected) :
    (events.foldl step s).status c = .rejected := rejected_request_stays_closed s c events rejected

/-- W3: offline nothing is decided; a reconnect keeps every request and makes a pending one
actionable again. -/
theorem w3_reconnect (s : ApprovalPanel) (call : Model.ApprovalSlot) (allow : Bool) :
    answer (disconnect s) call allow = disconnect s ∧ (reconnect (disconnect s)).status = s.status ∧
      (s.status call = .pending → actionable (reconnect (disconnect s)) call) :=
  ⟨offline_cannot_decide s call allow, reconnect_preserves_every_request s, pending_request_actionable_again s call⟩

/-- W4: an actionable request, once allowed, runs. -/
theorem w4_progress (s : ApprovalPanel) (call : Model.ApprovalSlot) (ready : actionable s call) :
    (dispatch (answer s call true) call).status call = .executed := approval_can_progress s call ready

end Unit9.Spec
