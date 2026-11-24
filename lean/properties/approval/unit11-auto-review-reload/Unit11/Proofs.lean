import Unit11.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit11

attribute [local simp] Model.putAt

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

theorem generationRefinementNative (k : Model.CardOccurrence) :
    Model.NativeAgreement generationRefinement (sessionFieldExecution k)
      (fun op => ((sessionFieldExecution k).event op).map registrationInput) :=
  Model.nativeBySection _ _ _ (by intro e; cases e <;> rfl)

end Unit11
