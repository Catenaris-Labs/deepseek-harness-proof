import Model
import Lean.Data.Json


/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Unit11

attribute [local simp] Model.putAt

inductive ReviewState | idle | waiting (generation : Nat) | cancelled | executed
  deriving DecidableEq

structure ReloadState where
  preset : Model.ReviewPreset := .fullAccess
  generation : Nat := 0
  mounted : Bool := true
  calls : Nat → ReviewState := fun _ => .idle

def ReloadState.record (state : ReloadState) (call : Nat) (result : ReviewState) : ReloadState :=
  { state with calls := Model.putAt state.calls call result }

def selectAuto (state : ReloadState) : ReloadState :=
  if state.mounted then { state with preset := .auto } else state

def unload (state : ReloadState) : ReloadState :=
  { state with
    preset := .fullAccess
    mounted := false
    calls := fun call => match state.calls call with
      | .waiting _ => .cancelled
      | previous => previous }

def enable (state : ReloadState) : ReloadState :=
  { state with mounted := true, generation := state.generation + 1 }

def startCall (state : ReloadState) (call : Nat) : ReloadState :=
  if state.calls call = .idle then
    if state.preset = .auto then state.record call (.waiting state.generation)
    else state.record call .executed
  else state

def allowReview (state : ReloadState) (call generation : Nat) : ReloadState :=
  if state.mounted ∧ state.calls call = .waiting generation ∧ state.generation = generation then
    state.record call .executed
  else state

/-- A bundle can be disabled/enabled repeatedly before a late review reply. -/
def reloads (s : ReloadState) : Nat → ReloadState
  | 0 => s
  | n + 1 => enable (unload (reloads s n))

structure ReviewReloadInput where
  reviewInFlight : Bool
  toggleBundle : Bool
  deriving FromJson

structure ReviewReloadOutput where
  reviewed : List Nat
  presets : List String
  heldMarkerAbsent : Option Bool
  oldSignalAborted : Bool
  calls : List Model.ReviewCallResult
  deriving FromJson

def observe : ReviewState → Model.ReviewCallResult
  | .executed => ⟨true, false, none⟩
  | .cancelled => ⟨false, true, some "ABORTED_BEFORE_DISPATCH"⟩
  | _ => ⟨false, false, none⟩

def judge (input : ReviewReloadInput) (out : ReviewReloadOutput) : Option String := do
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

inductive ReviewReload | lateA | auto | unload | load
  deriving FromJson

abbrev ReviewReloadStep := Model.ReviewWebStep (Fin 3) ReviewReload

instance : FromJson ReviewReloadStep := ⟨Model.decodeReviewStep Model.reviewSlotsABC⟩

private def releaseHeld (s : ReloadState) (id : Nat) : ReloadState :=
  match s.calls id with
  | .waiting generation => allowReview s id generation
  | _ => s

private def webStep (s : ReloadState) : ReviewReloadStep → ReloadState
  | .other .lateA => allowReview s 0 0
  | .other .auto => selectAuto s | .other .unload => unload s | .other .load => enable s
  | .start slot => startCall s slot.val
  | .allow slot => releaseHeld s slot.val

private def slotLabel : ReviewState → String
  | .idle => "idle" | .waiting _ => "review" | .cancelled => "cancelled" | .executed => "ok"

def traceSteps (ops : List ReviewReloadStep) : List Json := Id.run do
  let mut s : ReloadState := {}
  let mut rows := #[]
  for op in ops do
    s := webStep s op
    rows := rows.push <| Json.mkObj [("preset", toJson (if s.preset = .auto then "auto" else "danger-full-access")),
      ("mounted", toJson s.mounted), ("generation", toJson s.generation),
      ("slots", toJson ((List.range 3).map fun id => slotLabel (s.calls id))),
      ("effects", toJson ((List.range 3).map fun id => if s.calls id = .executed then 1 else 0))]
  return rows.toList

def browserStages (i : ReviewReloadInput) : List Json :=
  let first := startCall (selectAuto {}) 0
  let before := if i.reviewInFlight then first else allowReview first 0 0
  let removed := unload before
  let restored := if i.toggleBundle then enable (startCall removed 1) else startCall (enable removed) 1
  let third := startCall restored 2
  let selected := selectAuto third
  let done := allowReview (startCall selected 3) 3 selected.generation
  let row := fun (s : ReloadState) => Json.mkObj [
    ("preset",toJson (if s.preset = .auto then "auto" else "danger-full-access")),
    ("writes",toJson ((List.range 4).map (fun k => decide (s.calls k = .executed)))),
    ("outcomes",toJson ((List.range 4).filterMap fun k => match s.calls k with
      | .executed => some (k,"ok") | .cancelled => some (k,"ABORTED_BEFORE_DISPATCH") | _ => none))]
  [first,before,removed,restored,third,selected,done].map row

inductive RegistrationEvent | select | unload | enable | beginCall (id : Nat) | allow (id generation : Nat)

def registrationStep (s : ReloadState) : RegistrationEvent → ReloadState
  | .select => selectAuto s
  | .enable => enable s
  | .unload => unload s
  | .beginCall id => startCall s id
  | .allow id g => allowReview s id g

def registrationInput : Model.RegistrationOp → RegistrationEvent
  | .enable => .enable
  | .unload => .unload

end Unit11
