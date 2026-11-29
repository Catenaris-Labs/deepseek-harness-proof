import Model.Session

namespace Model

/-! Regression frame for the cold-recovery fixes (#2 and #6).

`recoveryMachine false` is the original Host: its restart keeps undecided asks
open and loses claimed prompts. The fixed machine differs only at a restart.
These theorems state exactly where: at a restart with a claimed prompt or an
undecided ask, and nowhere else, over every finite session history. -/

/-- A restart neither fix is meant to change: no prompt is claimed and every ask has a decision. -/
def QuietRestart (s : SessionState) : Prop :=
  (∀ r ∈ s.prompts, r.place ≠ .claimed) ∧ (∀ id a, s.asks id = some a → a.decision.isSome)

private theorem journal_restart_frame (p : PromptLocation) (h : p ≠ .claimed) :
    (promptJournal true).step p .restart = (promptJournal false).step p .restart := by
  cases p <;> simp_all [promptJournal]

/-- At one restart, the two machines agree exactly when the restart is quiet. -/
theorem quiet_iff_restart_unchanged (s : SessionState) :
    QuietRestart s ↔ (recoveryMachine true).step s .restart = (recoveryMachine false).step s .restart := by
  constructor
  · rintro ⟨prompts, asks⟩
    simp only [recoveryMachine, sessionStep, ite_true]
    congr 1
    · funext id
      cases hid : s.asks id with
      | none => rfl
      | some a =>
        have hs := asks id a hid
        cases hd : a.decision with
        | none => simp [hd] at hs
        | some d => cases a; simp_all [closeApproval]
    · apply List.map_congr_left
      intro r hr
      rw [journal_restart_frame r.place (prompts r hr)]
  · intro heq
    simp only [recoveryMachine, sessionStep, ite_true] at heq
    have hasks := congrArg SessionState.asks heq
    have hprompts := congrArg SessionState.prompts heq
    simp only at hasks hprompts
    refine ⟨fun r hr hc => ?_, fun id a hid => ?_⟩
    · have := List.map_inj_left.mp hprompts r hr
      simp [hc, promptJournal] at this
    · have := congrFun hasks id
      rw [hid] at this
      cases a with
      | mk owner decision => cases decision <;> simp_all [closeApproval]

/-- Away from a restart, or at a quiet one, one step of the two machines is the same. -/
theorem recovery_step_frame (s : SessionState) (e : SessionOp) (h : e = .restart → QuietRestart s) :
    (recoveryMachine true).step s e = (recoveryMachine false).step s e := by
  cases e
  case restart => exact (quiet_iff_restart_unchanged s).mp (h rfl)
  all_goals simp [recoveryMachine]

/-- Every restart in `es`, replayed by the fixed machine from `s`, is quiet. -/
def QuietRun : SessionState → List SessionOp → Prop
  | _, [] => True
  | s, e :: rest => (e = .restart → QuietRestart s) ∧ QuietRun ((recoveryMachine true).step s e) rest

/-- Regression frame: on every history whose restarts are quiet, the fixed and the original
    recovery reach the same state. -/
theorem recovery_frame (s : SessionState) (es : List SessionOp) (h : QuietRun s es) :
    (recoveryMachine true).runFrom s es = (recoveryMachine false).runFrom s es := by
  induction es generalizing s with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨he, hrest⟩ := h
    have step := recovery_step_frame s e he
    simp only [Smh.Machine.runFrom, List.foldl_cons] at *
    rw [← step]
    exact ih _ hrest

/-- The same frame for every per-event observation the recordings compare. -/
theorem recovery_replay_frame {β : Type} (observe : SessionState → SessionOp → β)
    (s : SessionState) (es : List SessionOp) (h : QuietRun s es) :
    (recoveryMachine true).replayFrom observe s es = (recoveryMachine false).replayFrom observe s es := by
  induction es generalizing s with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨he, hrest⟩ := h
    simp only [Smh.Machine.replayFrom]
    rw [← recovery_step_frame s e he, ih _ hrest]

end Model
