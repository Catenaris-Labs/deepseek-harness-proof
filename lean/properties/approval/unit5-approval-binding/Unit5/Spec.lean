import Unit5.Proofs

/-! The rules of `spec/approval/unit5-approval-binding.md` as theorems about the model.

`step` applies one reply or cancellation to the pending approvals, keyed by approval slot;
`replay` runs a sequence. The original `2e39e70` and the fork `254a15c` agree on this unit:
its comparison shows no difference and no judge rejection on either. -/

open Lean

namespace Unit5.Spec

/-- A1: only the call's own approval can allow it; a reply to another slot changes nothing,
and without its own `approve` a slot never becomes allowed. -/
theorem a1_own_grant (s : PendingApprovals) (slot target : Model.ApprovalSlot) (event : ReplyCommand) (h : slot ≠ target)
    (actions : List (Model.ApprovalSlot × ReplyCommand)) (before : s slot ≠ some .allowed) (noGrant : (slot, .approve) ∉ actions) :
    step s (target, event) slot = s slot ∧ ∀ state ∈ replay s actions, state slot ≠ some .allowed :=
  ⟨step_other s slot target event h, replay_no_ungranted_approval s slot actions before noGrant⟩

theorem a1_origin (s : PendingApprovals) (slot : Model.ApprovalSlot) (action : Model.ApprovalSlot × ReplyCommand)
    (before : s slot ≠ some .allowed) (after : step s action slot = some .allowed) : action = (slot, .approve) :=
  approval_origin s slot action before after

/-- A2: a cancellation that comes first is final; later replies change nothing, and a
settled decision is not changed by a later cancellation. -/
theorem a2_cancel_final (s : PendingApprovals) (slot : Model.ApprovalSlot) (actions : List (Model.ApprovalSlot × ReplyCommand))
    (h : s slot = none) : ∀ state ∈ replay (step s (slot, .cancel)) actions, state slot = some .cancelled :=
  cancelled_stays_cancelled s slot actions h

theorem a2_settled (s : PendingApprovals) (slot : Model.ApprovalSlot) (actions : List (Model.ApprovalSlot × ReplyCommand))
    (h : s slot ≠ none) : ∀ state ∈ replay s actions, state slot = s slot :=
  replay_terminal s slot actions h

/-- A3: each approval is decided once, by its own ID: a decided slot never changes again,
whatever other approvals do in between. -/
theorem a3_one_decision (s : PendingApprovals) (slot : Model.ApprovalSlot) (action : Model.ApprovalSlot × ReplyCommand)
    (h : s slot ≠ none) : step s action slot = s slot := step_terminal s slot action h

end Unit5.Spec
