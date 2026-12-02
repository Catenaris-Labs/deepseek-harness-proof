import Unit28.Proofs

/-! The rules of `spec/agents/unit28-sibling-agents.md` as theorems about the model.

`receive` delivers one child's result to the parent's mailbox; `matching` is a call's
result history; `notice` the completion notice. The original `2e39e70` and the fork
`254a15c` agree on this unit: its comparison shows no difference and no judge rejection on
either. -/

open Lean

namespace Unit28.Spec

/-- C1: calls are keyed by Session and call ID; a sibling's result does not change another
call's history, and replay routes each result to its own child. -/
theorem c1_keyed (a b : Model.SessionId) (callId : Model.ToolCallId) (h : a ≠ b) (k : Model.InvocationKey)
    (r : ChildCallResult) (hr : r.key.sessionId ≠ k.sessionId) (before after : List ChildCallResult) :
    (Model.InvocationKey.mk a callId) ≠ ⟨b, callId⟩ ∧ matching k (before ++ r :: after) = matching k (before ++ after) :=
  ⟨siblings_have_distinct_keys a b callId h, sibling_result_does_not_change_history k r hr before after⟩

theorem c1_routed (events : List ChildCallResult) (key : Model.InvocationKey) :
    matching key (events.foldl receive {}).results = events.filter (fun r => decide (r.key = key)) :=
  replay_routes_to_child events key

/-- C2: a notice names the child that completed, whatever the order. -/
theorem c2_sender (a b : ChildCallResult) (h : a.key.sessionId ≠ b.key.sessionId) :
    [notice b, notice a].filter (fun n => decide (n.sender = a.key.sessionId)) = [notice a] :=
  notice_keeps_sender_after_reordering a b h

/-- C3: one notice per settlement, in settlement order, each carrying its own result. -/
theorem c3_notices (s : Mailbox) (events : List ChildCallResult) :
    events.foldl receive s = ⟨s.results ++ events, s.notices ++ events.map notice⟩ := mailbox_replay s events

end Unit28.Spec
