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

/-- A bundle can be disabled/enabled repeatedly before a late review reply. -/
def reloads (s : State) : Nat → State
  | 0 => s
  | n + 1 => enable (unload (reloads s n))

theorem generations_after_reloads (s : State) (n : Nat) :
    (reloads s n).generation = s.generation + n := by
  induction n with
  | zero => simp [reloads]
  | succ n ih => simp [reloads, enable, unload, ih, Nat.add_assoc]

theorem old_reply_after_any_reload (s : State) (n id : Nat) :
    allowReview (reloads s (n + 1)) id s.generation = reloads s (n + 1) := by
  have different : (reloads s (n+1)).generation ≠ s.generation := by
    rw [generations_after_reloads]; omega
  simp [allowReview, different]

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

inductive WebOp | lateA | auto | callA | allowA | unload | load | callB | allowB | callC | allowC
  deriving FromJson

private def releaseHeld (s : State) (id : Nat) : State :=
  match s.calls id with
  | .waiting generation => allowReview s id generation
  | _ => s

private def webStep (s : State) : WebOp → State
  | .lateA => allowReview s 0 0
  | .auto => selectAuto s | .unload => unload s | .load => enable s
  | .callA => startCall s 0 | .allowA => releaseHeld s 0
  | .callB => startCall s 1 | .allowB => releaseHeld s 1
  | .callC => startCall s 2 | .allowC => releaseHeld s 2

private def slotLabel : ReviewState → String
  | .idle => "idle" | .waiting _ => "review" | .cancelled => "cancelled" | .executed => "ok"

def traceSteps (ops : List WebOp) : List Json := Id.run do
  let mut s : State := {}
  let mut rows := #[]
  for op in ops do
    s := webStep s op
    rows := rows.push <| Json.mkObj [("preset", toJson (if s.preset = .auto then "auto" else "danger-full-access")),
      ("mounted", toJson s.mounted), ("generation", toJson s.generation),
      ("slots", toJson ((List.range 3).map fun id => slotLabel (s.calls id))),
      ("effects", toJson ((List.range 3).map fun id => if s.calls id = .executed then 1 else 0))]
  return rows.toList


def browserStages (i : Input) : List Json :=
  let first := startCall (selectAuto {}) 0
  let before := if i.reviewInFlight then first else allowReview first 0 0
  let removed := unload before
  let restored := if i.toggleBundle then enable (startCall removed 1) else startCall (enable removed) 1
  let third := startCall restored 2
  let selected := selectAuto third
  let done := allowReview (startCall selected 3) 3 selected.generation
  let row := fun (s : State) => Json.mkObj [
    ("preset",toJson (if s.preset = .auto then "auto" else "danger-full-access")),
    ("writes",toJson ((List.range 4).map (fun k => decide (s.calls k = .executed)))),
    ("outcomes",toJson ((List.range 4).filterMap fun k => match s.calls k with
      | .executed => some (k,"ok") | .cancelled => some (k,"ABORTED_BEFORE_DISPATCH") | _ => none))]
  [first,before,removed,restored,third,selected,done].map row

end Unit11
