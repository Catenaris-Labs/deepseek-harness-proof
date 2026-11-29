import Model.Proofs.FullSession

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
theorem legacy_recovery_frame (s : SessionState) (es : List SessionOp) (h : QuietRun s es) :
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

/-- Every old history retains precisely its old transition semantics, including nonquiet restarts. -/
theorem recovery_without_discard (s : SessionState) (events : List SessionOp) (fixed : Bool) :
    (durableRecovery fixed).runFrom s (events.map RecoveryEvent.session) =
      (recoveryMachine fixed).runFrom s events := by
  induction events generalizing s with
  | nil => rfl
  | cons e rest ih => exact ih ((recoveryMachine fixed).step s e)

private theorem lost_in_claim (r : PromptRow) (lost : r.place = .lost) (rs : List PromptRow)
    (h : r ∈ rs) (turn : Bool) : r ∈ claimRows turn rs := by
  induction rs generalizing turn with
  | nil => simp at h
  | cons a tail ih =>
    rcases List.mem_cons.mp h with eq | more
    · subst a; simp [claimRows, lost]
    · unfold claimRows; split <;> exact List.mem_cons_of_mem _ (ih more _)

private theorem lost_in_steer (r : PromptRow) (lost : r.place = .lost) (rs : List PromptRow)
    (h : r ∈ rs) (id : MessageId) (part : SteerPart) : r ∈ steerRows id part rs := by
  induction rs with
  | nil => simp at h
  | cons a tail ih =>
    rcases List.mem_cons.mp h with eq | more
    · subst a; cases part <;> by_cases same : r.identity.messageId = id <;> simp [steerRows, same, lost]
    · cases part <;> simp only [steerRows] <;> split
      all_goals first | exact List.mem_cons_of_mem _ (ih more) | split <;> simp [more] | exact List.mem_cons_of_mem _ more

private theorem recovered_prompts (s : SessionState) (e : SessionOp) :
    ((durableRecovery true).step s (.session e)).prompts = promptStep s.prompts e := by
  have h := inboxProjection.step s e
  cases e <;> exact h

private theorem lost_survives (s : SessionState) (r : PromptRow) (lost : r.place = .lost)
    (h : r ∈ s.prompts) (e : RecoveryEvent) : r ∈ ((durableRecovery true).step s e).prompts := by
  cases e with
  | discard ids =>
    exact List.mem_map.mpr ⟨r,h,by simp [discardClaim,lost]⟩
  | session op =>
    rw [recovered_prompts]; cases op <;> try exact h
    case claim => exact lost_in_claim r lost _ h _
    case steer => exact lost_in_steer r lost _ h _ _
    case submit => simp only [promptStep]; split <;> simp [h]
    case recordUser => exact List.mem_map.mpr ⟨r,h,by simp [lost]⟩
    case restart => exact List.mem_map.mpr ⟨r,h,by cases r; simp_all [promptJournal]⟩

/-- The discarded row (including its request ID, message ID and lane) survives any
    intervening history as a tombstone, even if an unrelated claim occurs. -/
theorem discarded_claim_after_restart (s : SessionState) (r : PromptRow)
    (hr : r ∈ s.prompts) (ids : List MessageId) (named : r.identity.messageId ∈ ids)
    (claimed : r.place = .claimed) (between : List RecoveryEvent) :
    {r with place := .lost} ∈ ((durableRecovery true).runFrom s
      (.discard ids :: between ++ [.session .restart])).prompts := by
  have persist (st : SessionState) (es : List RecoveryEvent) (h : {r with place := .lost} ∈ st.prompts) :
      {r with place := .lost} ∈ ((durableRecovery true).runFrom st es).prompts := by
    induction es generalizing st with
    | nil => exact h
    | cons e rest ih => exact ih _ (lost_survives st _ rfl h e)
  apply persist ((durableRecovery true).step s (.discard ids))
  exact List.mem_map.mpr ⟨r,hr,by simp [discardClaim,claimed,named]⟩

private def NoClaimFor (id : MessageId) (rows : List PromptRow) : Prop :=
  ∀ r ∈ rows, r.identity.messageId = id → r.place ≠ .claimed

/-- At a claim, every claimed row for this ID already existed as such before the
    operation. All other events, including retries, steering and further restarts, are allowed. -/
def NoReclaim (id : MessageId) : SessionState → List RecoveryEvent → Prop
  | _, [] => True
  | s, e :: rest => (match e with
      | .session (.claim turn) => ∀ r ∈ claimRows turn s.prompts, r.identity.messageId = id →
          r.place = .claimed → r ∈ s.prompts
      | _ => True) ∧ NoReclaim id ((durableRecovery true).step s e) rest

private theorem steer_no_claim (id : MessageId) (rows : List PromptRow) (other : MessageId)
    (part : SteerPart) (h : NoClaimFor id rows) : NoClaimFor id (steerRows other part rows) := by
  unfold NoClaimFor at *
  induction rows with
  | nil => simp [steerRows]
  | cons a rs ih =>
    have tail := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    have head := h a (List.mem_cons_self)
    cases part <;> simp only [steerRows] <;> split
    all_goals (repeat' split) <;> simp_all [List.mem_cons, List.mem_append] <;> grind

private theorem no_claim_between (id : MessageId) (s : SessionState) (es : List RecoveryEvent)
    (trace : NoReclaim id s es) (h : NoClaimFor id s.prompts) :
    NoClaimFor id ((durableRecovery true).runFrom s es).prompts := by
  induction es generalizing s with
  | nil => exact h
  | cons e rest ih =>
    obtain ⟨first, more⟩ := trace
    apply ih _ more
    cases e with
    | discard ids =>
      intro r hr same claimed
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      unfold discardClaim at same claimed
      split at claimed <;> simp_all [discardClaim, NoClaimFor]
    | session op =>
      rw [recovered_prompts]; cases op <;> try exact h
      case claim => intro r hr same hc; exact h r (first r hr same hc) same hc
      case steer => exact steer_no_claim _ _ _ _ h
      case submit =>
        simp only [promptStep]; split
        · exact h
        · intro r hr; simp only [List.mem_append, List.mem_singleton] at hr
          rcases hr with old | rfl
          · exact h r old
          · simp
      case recordUser =>
        intro r hr same claimed
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
        split at claimed <;> simp_all [NoClaimFor]
      case restart =>
        intro r hr same claimed
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
        cases loc : a.place <;> simp [loc, promptJournal] at claimed

private theorem restart_queue_frame (id : MessageId) (rows : List PromptRow) (quiet : NoClaimFor id rows) :
    let queued := fun (r : PromptRow) => r.identity.messageId == id && r.place == .queued
    (promptStep rows .restart).filter queued = rows.filter queued := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have tail := ih (fun a ha => quiet a (List.mem_cons_of_mem _ ha))
    have head := quiet r List.mem_cons_self
    cases r with
    | mk identity lane place =>
      cases place <;> by_cases same : identity.messageId = id <;>
        simp_all [promptStep, promptJournal]

/-- Across the final restart the named ID's queued rows are identical, including lane,
    order and multiplicity. Intervening submissions are evaluated before this comparison. -/
theorem discard_restart_does_not_enqueue (s : SessionState) (ids : List MessageId)
    (id : MessageId) (named : id ∈ ids) (between : List RecoveryEvent)
    (trace : NoReclaim id ((durableRecovery true).step s (.discard ids)) between) :
    let queued := fun (r : PromptRow) => r.identity.messageId == id && r.place == .queued
    (((durableRecovery true).runFrom s (.discard ids :: between ++ [.session .restart])).prompts.filter queued) =
      (((durableRecovery true).runFrom s (.discard ids :: between)).prompts.filter queued) := by
  let st := (durableRecovery true).step s (.discard ids)
  have cleared : NoClaimFor id st.prompts := by
    intro r hr same hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    unfold discardClaim at same hc
    split at hc <;> simp_all [discardClaim]
  have quiet := no_claim_between id st between trace cleared
  simp only [Smh.Machine.runFrom, List.foldl_cons, List.foldl_append, List.foldl_nil]
  rw [recovered_prompts]
  exact restart_queue_frame id _ quiet

def QuietRecoveryHistory : SessionState → List RecoveryEvent → Prop
  | _, [] => True
  | s, e :: rest => (match e with
      | .session op => op = .restart → QuietRestart s
      | .discard _ => True) ∧ QuietRecoveryHistory ((durableRecovery true).step s e) rest

/-- The two closer policies agree throughout any history with quiet restarts, including
    restarts made quiet by an explicit discard of the outstanding claims. -/
theorem recovery_frame (s : SessionState) (es : List RecoveryEvent) (h : QuietRecoveryHistory s es) :
    (durableRecovery true).runFrom s es = (durableRecovery false).runFrom s es := by
  induction es generalizing s with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨quiet, more⟩ := h
    have step : (durableRecovery true).step s e = (durableRecovery false).step s e := by
      cases e with
      | session op => exact recovery_step_frame s op quiet
      | discard _ => rfl
    simp only [Smh.Machine.runFrom, List.foldl_cons] at *
    rw [← step]
    exact ih _ more

end Model
