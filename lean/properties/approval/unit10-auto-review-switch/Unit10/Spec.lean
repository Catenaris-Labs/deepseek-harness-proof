import Unit10.Proofs

/-! The rules of `spec/approval/unit10-auto-review-switch.md` as theorems about the model.

`ReviewTurn` is one Turn's calls; `switchToAuto`, `startCall`, `review`, `answer`,
`cancel` and `dispatch` its transitions. The original `2e39e70` and the fork `254a15c`
agree on this unit: its comparison shows no difference and no judge rejection on
either. -/

open Lean

namespace Unit10.Spec

/-- A1: switching to Auto keeps every pending call and its binding; the original human
approval still lets that call run. -/
theorem a1_switch (turn : ReviewTurn) (call : Nat) (pending : turn.calls call = some .humanPending) :
    (switchToAuto turn).calls = turn.calls ∧
      (dispatch (answer (switchToAuto turn) call true) call).calls call = some .executed :=
  ⟨switch_preserves_all_pending_calls turn, original_human_approval_still_progresses turn call pending⟩

/-- A2: a later call waits for review, runs once the review allows it, and only a ready
call can newly run. -/
theorem a2_review (turn : ReviewTurn) (call : Nat) (fresh : turn.calls call = none) :
    (dispatch (startCall (switchToAuto turn) call) call).calls call = some .reviewPending ∧
      (dispatch (review (startCall (switchToAuto turn) call) call true) call).calls call = some .executed :=
  ⟨new_call_waits_for_review turn call fresh, allowed_new_call_progresses turn call fresh⟩

theorem a2_ready (turn : ReviewTurn) (call : Nat) (before : turn.calls call ≠ some .executed)
    (after : (dispatch turn call).calls call = some .executed) : turn.calls call = some .ready :=
  only_ready_calls_can_newly_execute turn call before after

/-- A3: a cancellation wins over a late allowing review and absorbs later events. -/
theorem a3_cancel (turn : ReviewTurn) (call : Nat) (events : List ReviewSwitchEvent)
    (closed : turn.calls call = some .cancelled) :
    (dispatch (review (cancel turn call) call true) call).calls call = some .cancelled ∧
      (events.foldl step turn).calls call = some .cancelled :=
  ⟨late_review_cannot_reopen_cancelled_call turn call, cancelled_slot_absorbs_future_turn_events turn call events closed⟩

/-- A4: each answer is attributed to its own call. -/
theorem a4_attributed (turn : ReviewTurn) (call other : Nat) (different : other ≠ call) (allow : Bool) :
    (answer turn call allow).calls other = turn.calls other :=
  approval_does_not_change_other_calls turn call other different allow

end Unit10.Spec
