import Unit10.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit10

attribute [local simp] Model.putAt

theorem switch_preserves_all_pending_calls (turn : ReviewTurn) :
    (switchToAuto turn).calls = turn.calls := rfl

theorem only_ready_calls_can_newly_execute (turn : ReviewTurn) (call : Nat)
    (before : turn.calls call ≠ some .executed)
    (after : (dispatch turn call).calls call = some .executed) :
    turn.calls call = some .ready := by
  by_cases ready : turn.calls call = some .ready
  · exact ready
  · exact False.elim (before (by simpa [dispatch, ready] using after))

theorem original_human_approval_still_progresses (turn : ReviewTurn) (call : Nat)
    (pending : turn.calls call = some .humanPending) :
    (dispatch (answer (switchToAuto turn) call true) call).calls call = some .executed := by
  simp [dispatch, answer, switchToAuto, pending, ReviewTurn.record]

theorem new_call_waits_for_review (turn : ReviewTurn) (call : Nat) (fresh : turn.calls call = none) :
    (dispatch (startCall (switchToAuto turn) call) call).calls call = some .reviewPending := by
  simp [dispatch, startCall, switchToAuto, fresh, ReviewTurn.record]

theorem allowed_new_call_progresses (turn : ReviewTurn) (call : Nat) (fresh : turn.calls call = none) :
    (dispatch (review (startCall (switchToAuto turn) call) call true) call).calls call = some .executed := by
  simp [dispatch, review, startCall, switchToAuto, fresh, ReviewTurn.record]

theorem approval_does_not_change_other_calls (turn : ReviewTurn) (call other : Nat)
    (different : other ≠ call) (allow : Bool) :
    (answer turn call allow).calls other = turn.calls other := by
  unfold answer
  split <;> simp [ReviewTurn.record, different]

theorem late_review_cannot_reopen_cancelled_call (turn : ReviewTurn) (call : Nat) :
    (dispatch (review (cancel turn call) call true) call).calls call = some .cancelled := by
  simp [dispatch, review, cancel, ReviewTurn.record]

theorem cancelled_slot_absorbs_future_turn_events (t : ReviewTurn) (id : Nat) (events : List ReviewSwitchEvent)
    (closed : t.calls id = some .cancelled) : (events.foldl step t).calls id = some .cancelled := by
  induction events generalizing t with
  | nil => exact closed
  | cons event rest ih =>
    apply ih
    cases event with
    | selectAuto => exact closed
    | beginCall target | human target _ | reviewer target _ | run target | stopCall target =>
      by_cases same : id = target <;>
        simp_all [step, startCall, answer, review, dispatch, cancel, ReviewTurn.record] <;> split <;> simp_all

def watchRefinement (k : Nat) : Smh.Refinement
    (⟨⟨.workspaceWrite,fun _ => none⟩,step⟩ : Smh.Machine ReviewTurn ReviewSwitchEvent)
    Model.watchedReview where
  state := watchProjection k
  event := watchKey k
  init := rfl
  step s e := by
    cases e with
    | selectAuto => rfl
    | beginCall id | human id _ | reviewer id _ | run id | stopCall id =>
      by_cases same : id = k
      · subst id
        cases slot : s.calls k <;> simp [step,watchKey,watchProjection,Model.watchedReview,Model.watchedStep,startCall,answer,
          review,dispatch,cancel,ReviewTurn.record,slot]
        all_goals first | rfl | split <;> simp_all
      · simp [step,watchKey,watchProjection,startCall,answer,review,dispatch,cancel,
          ReviewTurn.record,same,Ne.symm same]
        all_goals first | rfl | split <;> simp_all [Ne.symm same]

def sessionField (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol {} (fun e => .signal k (Model.SurfaceOp.review e))) Model.watchedReview :=
  Model.surfaceProjection k _ Model.CallSurface.review Model.SurfaceOp.review rfl (by intros; rfl)

theorem session_matches_component (k : Model.CardOccurrence) (id : Nat) (events : List (ReviewSwitchEvent)) :
    let r := watchRefinement id
    let inputs := events.filterMap r.event
    r.state ((⟨⟨.workspaceWrite,fun _ => none⟩,step⟩ : Smh.Machine ReviewTurn _).run events) = (sessionField k).state
      ((Model.sessionProtocol {} (fun e => .signal k (.review e))).run inputs) := by
  apply Model.same_protocol_trace (watchRefinement id) (sessionField k)
  simp [sessionField,Model.surfaceProjection]

theorem sessionFieldMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks ((sessionField k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

def sessionFieldExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine Model.watchedReview :=
  Model.reviewChannel.project k

theorem watchRefinementInHost (k : Nat) :
    Model.HostSubstitution (watchRefinement k) :=
  Model.substituteInHost _

theorem sessionFieldInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionFieldExecution k)) :=
  Model.replayInHost _

end Unit10
