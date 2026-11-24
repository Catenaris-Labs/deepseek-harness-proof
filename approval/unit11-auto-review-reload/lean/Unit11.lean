import Model
import Lean.Data.Json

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

theorem unload_migrates_session_to_full_access (state : ReloadState) :
    (unload state).preset = .fullAccess := rfl

theorem enabling_does_not_reselect_auto (state : ReloadState) :
    (enable (unload state)).preset = .fullAccess := rfl

theorem new_call_can_run_while_unmounted (state : ReloadState) (call : Nat) (fresh : state.calls call = .idle) :
    (startCall (unload state) call).calls call = .executed := by
  simp [startCall, unload, fresh, ReloadState.record]

theorem new_call_can_run_after_reload (state : ReloadState) (call : Nat) (fresh : state.calls call = .idle) :
    (startCall (enable (unload state)) call).calls call = .executed := by
  simp [startCall, enable, unload, fresh, ReloadState.record]

theorem reload_preserves_completed_effect (state : ReloadState) (call : Nat)
    (ran : state.calls call = .executed) :
    (enable (unload state)).calls call = .executed := by
  simp [enable, unload, ran]

theorem in_flight_old_review_stays_cancelled (state : ReloadState) (call generation : Nat)
    (waiting : state.calls call = .waiting generation) :
    (allowReview (enable (unload state)) call generation).calls call = .cancelled := by
  simp [allowReview, enable, unload, waiting]

theorem reselection_waits_for_new_reviewer (state : ReloadState) (call : Nat) (fresh : state.calls call = .idle) :
    (startCall (selectAuto (enable (unload state))) call).calls call = .waiting (state.generation + 1) := by
  simp [selectAuto, enable, unload, startCall, fresh, ReloadState.record]

theorem old_generation_cannot_answer_new_review (state : ReloadState) (call : Nat)
    (fresh : state.calls call = .idle) :
    (allowReview (startCall (selectAuto (enable (unload state))) call) call state.generation).calls call =
      .waiting (state.generation + 1) := by
  simp [allowReview, startCall, selectAuto, enable, unload, fresh, ReloadState.record]

theorem approving_new_review_progresses (state : ReloadState) (call : Nat) (fresh : state.calls call = .idle) :
    (allowReview (startCall (selectAuto (enable (unload state))) call) call (state.generation + 1)).calls call =
      .executed := by
  simp [allowReview, startCall, selectAuto, enable, unload, fresh, ReloadState.record]

/-- A bundle can be disabled/enabled repeatedly before a late review reply. -/
def reloads (s : ReloadState) : Nat → ReloadState
  | 0 => s
  | n + 1 => enable (unload (reloads s n))

theorem generations_after_reloads (s : ReloadState) (n : Nat) :
    (reloads s n).generation = s.generation + n := by
  induction n with
  | zero => simp [reloads]
  | succ n ih => simp [reloads, enable, unload, ih, Nat.add_assoc]

theorem old_reply_after_any_reload (s : ReloadState) (n id : Nat) :
    allowReview (reloads s (n + 1)) id s.generation = reloads s (n + 1) := by
  have different : (reloads s (n+1)).generation ≠ s.generation := by
    rw [generations_after_reloads]; omega
  simp [allowReview, different]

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

def generationRefinement : Smh.Refinement
    (⟨{},registrationStep⟩ : Smh.Machine ReloadState RegistrationEvent) Model.registration where
  state s := (s.mounted,s.generation)
  event | .enable => some .enable | .unload => some .unload | _ => none
  init := rfl
  step s e := by
    cases e <;> simp [registrationStep, selectAuto, startCall, allowReview, enable, unload,
      Model.registration, ReloadState.record] <;> grind

def sessionField (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol {} (fun e => .signal k (Model.SurfaceOp.registration e))) Model.registration :=
  Model.surfaceProjection k _ Model.CallSurface.registration Model.SurfaceOp.registration rfl (by intros; rfl)

/-- Reloading a registration can advance its generation without replacing an
    independent in-flight review. Check both observables on each reload edge. -/
theorem reload_preserves_review (s : Model.SessionState) (k : Model.CardOccurrence)
    (op : Model.RegistrationOp) :
    let next := Model.sessionStep s (.signal k (.registration op))
    (next.surfaces k).registration = Model.registration.step (s.surfaces k).registration op ∧
      (next.surfaces k).review = (s.surfaces k).review := by
  simp [Model.sessionStep,Model.surfaceStep,Model.putAt]

def reviewAcrossReload (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol {} (fun e => .signal k (Model.SurfaceOp.review e))) Model.watchedReview :=
  Model.surfaceProjection k _ Model.CallSurface.review Model.SurfaceOp.review (rfl) (by intros; rfl)

theorem session_matches_component (k : Model.CardOccurrence)  (events : List (RegistrationEvent)) :
    let r := generationRefinement
    let inputs := events.filterMap r.event
    r.state ((⟨{},registrationStep⟩ : Smh.Machine ReloadState _).run events) = (sessionField k).state
      ((Model.sessionProtocol {} (fun e => .signal k (.registration e))).run inputs) := by
  apply Model.same_protocol_trace (generationRefinement) (sessionField k)
  simp [sessionField,Model.surfaceProjection]

theorem sessionFieldMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks ((sessionField k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

theorem reviewAcrossReloadMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks ((reviewAcrossReload k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

def sessionFieldExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine Model.registration :=
  Model.registrationsChannel.project k

def reviewAcrossReloadExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine Model.watchedReview :=
  Model.reviewChannel.project k

theorem generationRefinementInHost :
    Model.HostSubstitution (generationRefinement) :=
  Model.substituteInHost _

theorem sessionFieldInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionFieldExecution k)) :=
  Model.replayInHost _

theorem reviewAcrossReloadInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (reviewAcrossReloadExecution k)) :=
  Model.replayInHost _

def registrationInput : Model.RegistrationOp → RegistrationEvent
  | .enable => .enable
  | .unload => .unload

theorem generationRefinementNative (k : Model.CardOccurrence) :
    Model.NativeAgreement generationRefinement (sessionFieldExecution k)
      (fun op => ((sessionFieldExecution k).event op).map registrationInput) :=
  Model.nativeBySection _ _ _ (by intro e; cases e <;> rfl)

end Unit11
