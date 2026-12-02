import Unit17.Proofs
import Model.Proofs.AwaitWindow

/-! The rules of `spec/turns/unit17-stop-boundary.md` as theorems about the model.

The stop boundary is `step` over `StopBoundaryEvent`. On these rules the original `2e39e70`
and the fork `254a15c` agree; the unit's comparisons show no difference and no judge
rejection on either. Issue 10 is a stop inside the claim window, between taking a queued
prompt and writing its `user/message`: it breaks the rule that an accepted input stays
pending work. `Model.AwaitWindow` replays every paused schedule recorded on the real Host:
`runWindow false` is the original, `runWindow true` the fork. -/

open Lean

namespace Unit17.Spec

/-- S1: a stop withdraws a pending approval, keeps a settled one, skips an approved call not
yet dispatched, and a late answer or dispatch changes nothing. -/
theorem s1_unstarted (state : StopBoundaryState) (live : state.turn = .live) :
    (state.tool = .ready → (step state .stop).tool = .skipped) ∧
      (state.approval = .pending → (step state .stop).approval = .cancelled) ∧
      (state.approval = .allowed → (step state .stop).approval = .allowed) :=
  ⟨approved_but_undispatched_call_is_skipped state live, stopping_cancels_pending_approval state live,
    stopping_preserves_settled_approval state live⟩

/-- S2: a running foreground tool drains before the Turn closes and is recorded aborted;
its writes are kept. -/
theorem s2_drain (state : StopBoundaryState) (stopping : state.turn = .stopping) (running : state.tool = .running) :
    step state .close = state ∧ (step state .drained).tool = .aborted :=
  active_tool_must_drain_before_close state stopping running

/-- S3: after the stop, late output, tool requests, answers and dispatches change nothing;
the delivered text and writes are kept, and the Turn never goes live again. -/
theorem s3_late (state : StopBoundaryState) (late : String) (stopping : state.turn ≠ .live) (events : List StopBoundaryEvent) :
    [StopBoundaryEvent.approval, .output late, .toolRequest, .dispatch].foldl step state = state ∧
      (events.foldl step state).text = state.text ∧ (events.foldl step state).writes = state.writes ∧
      (events.foldl step state).turn ≠ .live :=
  ⟨late_events_cannot_dispatch_or_extend_output state late stopping,
    (stopped_trace_preserves_delivered_prefix state events stopping).1,
    (stopped_trace_preserves_delivered_prefix state events stopping).2,
    stop_never_goes_live_again state events stopping⟩

/-- S4: a drained Turn closes once, and a stopped Turn is terminal. -/
theorem s4_once (state : StopBoundaryState) (stopping : state.turn = .stopping) (drained : state.tool ≠ .running) :
    (step state .close).turn = .stopped ∧ (step (step state .close) .close).endings = state.endings + 1 :=
  a_drained_turn_closes_once state stopping drained

theorem s4_terminal (state : StopBoundaryState) (events : List StopBoundaryEvent) (stopped : state.turn = .stopped) :
    events.foldl step state = state := stopped_is_terminal state events stopped

/-- Issue 10 on the original: a stop inside the claim window drops the claimed prompt; it
is neither admitted nor queued, and every such schedule has no atomic order. The fork
puts the claim back, and every schedule settles like an atomic order. -/
theorem window_original_fails :
    let o := Model.AwaitWindow.observe (Model.AwaitWindow.runWindow false .window [.stop])
    o.users = [] ∧ o.nextTurn = [] ∧ o.nextStep = [] ∧ o.ends = ["aborted"] ∧ o.requeued = false :=
  Model.AwaitWindow.stop_in_window_loses_target

theorem window_fixed : ∀ ops ∈ Model.AwaitWindow.windowSchedules, Model.AwaitWindow.linearizable true ops :=
  Model.AwaitWindow.restoring_cancel_linearizes

end Unit17.Spec
