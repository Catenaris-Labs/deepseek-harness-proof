import Lean.Data.Json

open Lean

namespace Unit11

inductive Preset | auto | fullAccess
  deriving DecidableEq

inductive ReviewState | idle | waiting (generation : Nat) | cancelled | executed
  deriving DecidableEq

structure State where
  preset : Preset := .fullAccess
  generation : Nat := 0
  mounted : Bool := true
  calls : Nat → ReviewState := fun _ => .idle

def State.record (state : State) (call : Nat) (result : ReviewState) : State :=
  { state with calls := fun id => if id = call then result else state.calls id }

def selectAuto (state : State) : State :=
  if state.mounted then { state with preset := .auto } else state

def unload (state : State) : State :=
  { state with
    preset := .fullAccess
    mounted := false
    calls := fun call => match state.calls call with
      | .waiting _ => .cancelled
      | previous => previous }

def enable (state : State) : State :=
  { state with mounted := true, generation := state.generation + 1 }

def startCall (state : State) (call : Nat) : State :=
  if state.calls call = .idle then
    if state.preset = .auto then state.record call (.waiting state.generation)
    else state.record call .executed
  else state

def allowReview (state : State) (call generation : Nat) : State :=
  if state.mounted ∧ state.calls call = .waiting generation ∧ state.generation = generation then
    state.record call .executed
  else state

theorem unload_migrates_session_to_full_access (state : State) :
    (unload state).preset = .fullAccess := rfl

theorem enabling_does_not_reselect_auto (state : State) :
    (enable (unload state)).preset = .fullAccess := rfl

theorem new_call_can_run_while_unmounted (state : State) (call : Nat) (fresh : state.calls call = .idle) :
    (startCall (unload state) call).calls call = .executed := by
  simp [startCall, unload, fresh, State.record]

theorem new_call_can_run_after_reload (state : State) (call : Nat) (fresh : state.calls call = .idle) :
    (startCall (enable (unload state)) call).calls call = .executed := by
  simp [startCall, enable, unload, fresh, State.record]

theorem reload_preserves_completed_effect (state : State) (call : Nat)
    (ran : state.calls call = .executed) :
    (enable (unload state)).calls call = .executed := by
  simp [enable, unload, ran]

theorem in_flight_old_review_stays_cancelled (state : State) (call generation : Nat)
    (waiting : state.calls call = .waiting generation) :
    (allowReview (enable (unload state)) call generation).calls call = .cancelled := by
  simp [allowReview, enable, unload, waiting]

theorem reselection_waits_for_new_reviewer (state : State) (call : Nat) (fresh : state.calls call = .idle) :
    (startCall (selectAuto (enable (unload state))) call).calls call = .waiting (state.generation + 1) := by
  simp [selectAuto, enable, unload, startCall, fresh, State.record]

theorem old_generation_cannot_answer_new_review (state : State) (call : Nat)
    (fresh : state.calls call = .idle) :
    (allowReview (startCall (selectAuto (enable (unload state))) call) call state.generation).calls call =
      .waiting (state.generation + 1) := by
  simp [allowReview, startCall, selectAuto, enable, unload, fresh, State.record]

theorem approving_new_review_progresses (state : State) (call : Nat) (fresh : state.calls call = .idle) :
    (allowReview (startCall (selectAuto (enable (unload state))) call) call (state.generation + 1)).calls call =
      .executed := by
  simp [allowReview, startCall, selectAuto, enable, unload, fresh, State.record]

structure Input where
  reviewInFlight : Bool
  toggleBundle : Bool
  deriving FromJson

structure CallObservation where
  executed : Bool
  isError : Bool
  errorCode : Option String
  deriving DecidableEq, FromJson

structure Output where
  reviewed : List Nat
  presets : List String
  heldMarkerAbsent : Option Bool
  oldSignalAborted : Bool
  calls : List CallObservation
  deriving FromJson

def observe : ReviewState → CallObservation
  | .executed => ⟨true, false, none⟩
  | .cancelled => ⟨false, true, some "ABORTED_BEFORE_DISPATCH"⟩
  | _ => ⟨false, false, none⟩

def judge (input : Input) (out : Output) : Option String := do
  let initial := startCall (selectAuto {}) 0
  let beforeUnload := if input.reviewInFlight then initial else allowReview initial 0 0
  let unmounted := unload beforeUnload
  let oldSettled := allowReview unmounted 0 0
  let replacement := if input.toggleBundle then enable (startCall oldSettled 1)
    else startCall (enable oldSettled) 1
  let afterReload := startCall replacement 2
  let pending := startCall (selectAuto afterReload) 3
  let done := allowReview pending 3 pending.generation
  if out.presets != ["workspace-write", "auto", "danger-full-access", "auto"] then
    return "preset audit did not show migration and explicit reselection in order"
  if out.reviewed != [0, 3] then
    return "calls under Full access or the new Auto reviewer did not take the expected path"
  if out.heldMarkerAbsent != (if input.reviewInFlight then some true else none)
      || out.oldSignalAborted != input.reviewInFlight then
    return "unload did not isolate the outstanding review"
  if out.calls != [0, 1, 2, 3].map (fun call => observe (done.calls call)) then
    return "unexpected cancellation, early dispatch, or missing side effect"
  none

end Unit11
