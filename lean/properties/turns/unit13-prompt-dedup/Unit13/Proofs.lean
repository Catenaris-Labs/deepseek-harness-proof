import Unit13.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit13

def consistent (s : SubmissionEntry) : Prop :=
  match s.phase with
  | .unseen => s.insertions = 0 ∧ s.claims = 0 ∧ s.executions = 0
  | .pending | .removed => s.insertions = 1 ∧ s.claims = 0 ∧ s.executions = 0
  | .claimed => s.insertions = 1 ∧ s.claims = 1 ∧ s.executions = 0
  | .executed => s.insertions = 1 ∧ s.claims = 1 ∧ s.executions = 1

theorem valid_admission_is_idempotent (s : SubmissionEntry) :
    admit (admit s true).1 true = admit s true := by
  by_cases h : s.phase = .unseen <;> simp [admit, h]

theorem absent_invalid_request_has_no_effect (s : SubmissionEntry) (h : s.phase = .unseen) :
    admit s false = (s, .rejected) := by
  simp [admit, h]

/-- A lost receipt has no effect on Host state. The same accepted identity
still gets an accepted receipt after it has left the pending queue. -/
theorem retry_after_claim_or_execution_is_read_only (s : SubmissionEntry)
    (h : s.phase = .claimed ∨ s.phase = .executed ∨ s.phase = .removed) (valid : Bool) :
    admit s valid = (s, .accepted) := by
  rcases h with h | h | h <;> simp [admit, h]

theorem step_preserves_consistency (s : SubmissionEntry) (op : SubmissionAction) (h : consistent s) :
    consistent (step s op) := by
  cases s with
  | mk phase ins cl ex =>
    cases op with
    | submit valid =>
      cases valid <;> cases phase <;> simp [consistent, step, admit] at h ⊢ <;> omega
    | claim => cases phase <;> simp [consistent, step, claim] at h ⊢ <;> omega
    | execute => cases phase <;> simp [consistent, step, execute] at h ⊢ <;> omega
    | remove => cases phase <;> simp [consistent, step, remove] at h ⊢ <;> omega

theorem replay_preserves_consistency (ops : List SubmissionAction) (s : SubmissionEntry) (h : consistent s) :
    consistent (ops.foldl step s) := by
  induction ops generalizing s with
  | nil => exact h
  | cons op rest ih => exact ih (step s op) (step_preserves_consistency s op h)

theorem repeated_delivery_never_inserts_or_executes_twice (ops : List SubmissionAction) :
    let s := ops.foldl step ({} : SubmissionEntry)
    s.insertions ≤ 1 ∧ s.claims ≤ 1 ∧ s.executions ≤ 1 := by
  intro s
  have h : consistent s := replay_preserves_consistency ops {} (by simp [consistent])
  unfold consistent at h
  split at h <;> omega

theorem one_request_does_not_change_another (entries : RequestKey → SubmissionEntry)
    (key other : RequestKey) (op : SubmissionAction) (different : other ≠ key) :
    update entries key op other = entries other := by
  simp [update, different]

/-- A previously recorded request still receives an accepted receipt. -/
def sharedRefinement (s : SubmissionEntry) : Smh.FnRefinement
    (Model.admittedPrompt (decide (s.phase ≠ .unseen))) (fun valid => decide ((admit s valid).2 = .accepted)) where
  input := id
  output := id
  agrees := by
    intro x
    by_cases seen : s.phase = .unseen <;> cases x <;> simp [admit, seen, Model.admittedPrompt]

/-- Delivery or removal can change the queue without forgetting an accepted ID. -/
def receiptRefinement : Smh.Refinement
    (⟨{},step⟩ : Smh.Machine SubmissionEntry SubmissionAction) Model.receiptIndex where
  state s := decide (s.phase ≠ .unseen)
  event | .submit valid => some valid | _ => none
  init := rfl
  step s e := by
    obtain ⟨p,i,c,x⟩ := s
    cases e with
    | submit valid => cases p <;> cases valid <;> rfl
    | claim | execute | remove => cases p <;> rfl

def durableReceipt (p : Model.PromptIdentity) : Smh.Refinement
    (Model.sessionProtocol {} (fun submit : Bool => if submit then .submit p true else .restart))
    Model.receiptIndex :=
  Model.receiptProjection p

theorem durableReceiptMixed (p : Model.PromptIdentity) :
    Model.promptsSlice.Tracks ((durableReceipt p).state) :=
  Model.promptsSlice.tracks _ (fun _ => rfl)

/-- With the full session alphabet, a receipt also survives claims, user
    admission to the transcript and arbitrary activity for other request IDs. -/
def receiptAcrossSession (p : Model.PromptIdentity) :
    Smh.Refinement Model.sessionMachine Model.receiptIndex := Model.receiptFor p.requestId

theorem receiptRefinementInHost :
    Model.HostSubstitution (receiptRefinement) :=
  Model.substituteInHost _

theorem durableReceiptInHost (p : Model.PromptIdentity) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (receiptAcrossSession p)) :=
  Model.replayInHost _

theorem receiptRefinementNative (p : Model.PromptIdentity) :
    Model.NativeAgreement receiptRefinement (receiptAcrossSession p)
      (fun op => ((receiptAcrossSession p).event op).map SubmissionAction.submit) :=
  Model.nativeBySection _ _ _ (fun _ => rfl)

end Unit13
