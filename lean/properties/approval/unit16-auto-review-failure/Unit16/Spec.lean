import Unit16.Proofs

/-! The rules of `spec/approval/unit16-auto-review-failure.md` as theorems about the model.

`step policy` applies a review result, a human answer or a dispatch to one call under the
approval policy; `atCall` applies it to one call of a Turn. The original `2e39e70` and the
fork `254a15c` agree on this unit: its comparison shows no difference and no judge
rejection on either. -/

open Lean

namespace Unit16.Spec

/-- F1: a technical review failure ends the call without asking or running it, and nothing
later changes that. -/
theorem f1_failure (policy : Policy) (fault : Fault) (actions : List ReviewAction) :
    step policy {} (.review (.failed fault)) = ⟨.reviewFailed fault, 0⟩ ∧
      actions.foldl (step policy) ⟨.reviewFailed fault, 0⟩ = ⟨.reviewFailed fault, 0⟩ :=
  ⟨technical_failure_never_asks_or_dispatches policy fault, failed_call_ignores_later_actions policy actions fault⟩

/-- F2: under `ask` a valid denial waits for a human; an allow runs the body once, a
denial is final. Under `never` the denial is terminal. -/
theorem f2_human :
    step .ask (step .ask {} (.review .denied)) .dispatch = ⟨.waitingForHuman, 0⟩ ∧
      step .never {} (.review .denied) = ⟨.reviewerDenied, 0⟩ ∧
      [ReviewAction.review .denied, .answer .allow, .dispatch, .dispatch].foldl (step .ask) {} = ⟨.completed, 1⟩ :=
  ⟨denial_under_ask_requires_human, denial_under_never_does_not_ask, human_grant_allows_exactly_one_dispatch⟩

theorem f2_denied (policy : Policy) (actions : List ReviewAction) :
    actions.foldl (step policy) (step policy ⟨.waitingForHuman, 0⟩ (.answer .deny)) = ⟨.humanDenied, 0⟩ :=
  human_denial_is_final policy actions

theorem f2_at_most_once (policy : Policy) (actions : List ReviewAction) (call : ReviewedCall) (valid : consistent call) :
    (actions.foldl (step policy) call).writes ≤ 1 := arbitrary_actions_execute_at_most_once policy actions call valid

/-- F3: decisions do not cross calls; after a failed call the next call still has its own
review and runs once it is allowed. -/
theorem f3_next (policy : Policy) (turn : ReviewCalls) (action : ReviewAction) :
    atCall policy turn .first action .next = turn .next ∧ atCall policy turn .next action .first = turn .first :=
  decisions_do_not_cross_calls policy turn action

end Unit16.Spec
