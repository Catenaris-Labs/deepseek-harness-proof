import Unit11.Proofs

/-! The rules of `spec/approval/unit11-auto-review-reload.md` as theorems about the model.

`ReloadState` is a Session's preset, reviewer generation and calls; `unload`, `enable`,
`selectAuto`, `startCall` and `allowReview` its transitions. The original `2e39e70` and
the fork `254a15c` agree on this unit: its comparison shows no difference and no judge
rejection on either. -/

open Lean

namespace Unit11.Spec

/-- R1: unloading moves the Session to Full access; loading again does not reselect Auto. -/
theorem r1_migrate (state : ReloadState) :
    (unload state).preset = .fullAccess ∧ (enable (unload state)).preset = .fullAccess :=
  ⟨unload_migrates_session_to_full_access state, enabling_does_not_reselect_auto state⟩

/-- R2: a review waiting at the unload stays cancelled whatever it later answers; a
finished call keeps its effect. -/
theorem r2_old_review (state : ReloadState) (call generation : Nat) (waiting : state.calls call = .waiting generation) :
    (allowReview (enable (unload state)) call generation).calls call = .cancelled :=
  in_flight_old_review_stays_cancelled state call generation waiting

theorem r2_completed (state : ReloadState) (call : Nat) (ran : state.calls call = .executed) :
    (enable (unload state)).calls call = .executed := reload_preserves_completed_effect state call ran

/-- R3: new calls run under Full access; after reselecting Auto they wait for the new
reviewer, which the old one cannot answer, and run once it allows. -/
theorem r3_full_access (state : ReloadState) (call : Nat) (fresh : state.calls call = .idle) :
    (startCall (unload state) call).calls call = .executed ∧ (startCall (enable (unload state)) call).calls call = .executed :=
  ⟨new_call_can_run_while_unmounted state call fresh, new_call_can_run_after_reload state call fresh⟩

theorem r3_new_reviewer (state : ReloadState) (call : Nat) (fresh : state.calls call = .idle) :
    (startCall (selectAuto (enable (unload state))) call).calls call = .waiting (state.generation + 1) ∧
      (allowReview (startCall (selectAuto (enable (unload state))) call) call state.generation).calls call =
        .waiting (state.generation + 1) ∧
      (allowReview (startCall (selectAuto (enable (unload state))) call) call (state.generation + 1)).calls call = .executed :=
  ⟨reselection_waits_for_new_reviewer state call fresh, old_generation_cannot_answer_new_review state call fresh,
    approving_new_review_progresses state call fresh⟩

/-- R4: every reload makes a new reviewer generation, and a reply from an older one changes
nothing. -/
theorem r4_generations (s : ReloadState) (n id : Nat) :
    (reloads s n).generation = s.generation + n ∧ allowReview (reloads s (n + 1)) id s.generation = reloads s (n + 1) :=
  ⟨generations_after_reloads s n, old_reply_after_any_reload s n id⟩

end Unit11.Spec
