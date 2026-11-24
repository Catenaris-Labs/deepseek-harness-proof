import Unit7.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit7

attribute [local simp] Model.lookupGranted

/-- Changing a different session's grant leaves this session's entire policy intact. -/
theorem other_session_unchanged (s : SessionGrants) (sourceOwner : Owner) (subject : Subject) (c : Change)
    (other : subject.live ≠ some c.owner) :
    resolve (applyChange s c) sourceOwner subject = resolve s sourceOwner subject := by
  cases subject <;> cases co : c.owner <;>
    simp_all [resolve, applyChange, Subject.live, hasExtra]

/-- A sequence of changes by other sessions leaves this subject's policy intact. -/
theorem other_sessions_trace_unchanged (s : SessionGrants) (sourceOwner : Owner) (subject : Subject)
    (changes : List Change) (other : ∀ c ∈ changes, subject.live ≠ some c.owner) :
    ∀ state ∈ replay s changes, resolve state sourceOwner subject = resolve s sourceOwner subject := by
  induction changes generalizing s with
  | nil => simp [replay]
  | cons c rest ih =>
    intro state member
    simp only [replay, List.mem_cons] at member
    rcases member with rfl | member
    · rfl
    · have keep := other_session_unchanged s sourceOwner subject c (other c (by simp))
      exact (ih (applyChange s c)
        (fun change mem => other change (List.mem_cons_of_mem _ mem)) state member).trans keep

/-- Reusing a session ID cannot inherit an extra grant, and neither can an agentless call. -/
theorem non_live_no_grant (s : SessionGrants) (sourceOwner : Owner) (subject : Subject)
    (nonLive : subject.live = none) : (resolve s sourceOwner subject).extra = [.shared] := by
  simp [resolve, nonLive]

/-- A deployment-wide grant remains available independent of session registrations. -/
theorem shared_always_writable (s : SessionGrants) (sourceOwner : Owner) (subject : Subject) :
    writable (resolve s sourceOwner subject) .shared = true := by
  cases live : subject.live with
  | none => simp [writable, resolve, live]
  | some owner => by_cases grant : hasExtra s.grants owner <;> simp [writable, resolve, live, grant]

/-- The last revoked grant removes that directory from the caller's future access. -/
theorem last_revocation_denies (s : SessionGrants) (owner : Owner) (handle : Handle)
    (last : ∀ k, k ≠ handle → s.grants owner k = false) :
    writable (resolve (applyChange s ⟨owner, handle, false⟩) owner owner.subject) .extra = false := by
  have empty (k : Handle) : (applyChange s ⟨owner, handle, false⟩).grants owner k = false := by
    by_cases same : k = handle
    · simp [applyChange, same]
    · simp [applyChange, same, last k same]
  cases owner <;> simp [writable, resolve, Owner.subject, Subject.live, Owner.workspace,
    hasExtra, empty .primary, empty .duplicate, empty .peer]

/-- A distinct surviving grant still permits writes after disposing one registration. -/
theorem other_registration_remains (s : SessionGrants) (owner : Owner) (removed kept : Handle)
    (distinct : kept ≠ removed) (active : s.grants owner kept = true) :
    writable (resolve (applyChange s ⟨owner, removed, false⟩) owner owner.subject) .extra = true := by
  have stillActive : (applyChange s ⟨owner, removed, false⟩).grants owner kept = true := by
    simp [applyChange, distinct, active]
  cases owner <;> cases kept <;>
    simp [writable, resolve, Owner.subject, Subject.live, hasExtra, stillActive]

/-- Every already resolved policy survives an arbitrary sequence of grant changes. -/
theorem retained_policy_unchanged (s : SessionGrants) (changes : List Change) :
    ∀ state ∈ replay s changes, state.retained = s.retained := by
  induction changes generalizing s with
  | nil => simp [replay]
  | cons c rest ih =>
    intro state member
    simp only [replay, List.mem_cons] at member
    rcases member with rfl | member
    · rfl
    · exact (ih (applyChange s c) state member).trans rfl

theorem denied_preserves_content (policy : Policy) (root : Root) (before : String)
    (denied : writable policy root = false) :
    write policy root before = ("FS_SANDBOX_DENIED", before) := by
  simp [write, denied]

def grantRefinement (owner : Owner) (handle : Handle) : Smh.Refinement
    (⟨{},fun s e => match e with | .edit c => applyChange s c | .capture o => capture s o⟩ :
      Smh.Machine SessionGrants GrantEvent) (Model.currentValue false) where
  state s := s.grants owner handle
  event | .edit c => if owner = c.owner ∧ handle = c.handle then some c.active else none
        | .capture _ => none
  init := rfl
  step s e := by cases e with
    | capture _ => rfl
    | edit c => by_cases h : owner = c.owner ∧ handle = c.handle <;> simp [applyChange,Model.currentValue,h]

def sessionWriteGrant (h : Handle) : Smh.Refinement
    (Model.sessionProtocol {} (fun allow => .service (.pathGrant (handleId h) "extra" allow)))
    (Model.currentValue false) where
  state s := decide ((handleId h,"extra") ∈ s.services.writeGrants)
  event := some
  init := rfl
  step s e := by
    cases e <;> simp [Model.sessionProtocol,Model.sessionStep,Model.serviceStep,Model.currentValue]

theorem sessionWriteGrantMixed (h : Handle) :
    Model.servicesSlice.Tracks ((sessionWriteGrant h).state) :=
  Model.servicesSlice.tracks _ (fun _ => rfl)

private def sessionWriteGrantDecoder (h : Handle) : Model.DecoderFor (sessionWriteGrant h) where
  read
    | .service (.pathGrant id "extra" val) => if id = handleId h then some val else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; simp

def sessionWriteGrantExecution (h : Handle) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution Model.servicesSlice (sessionWriteGrant h) (sessionWriteGrantDecoder h)) :=
  Model.protocolExecutionProjection Model.servicesSlice (sessionWriteGrant h) (sessionWriteGrantMixed h) (sessionWriteGrantDecoder h)

theorem grantRefinementInHost (owner : Owner) (handle : Handle) :
    Model.HostSubstitution (grantRefinement owner handle) :=
  Model.substituteInHost _

theorem sessionWriteGrantInHost (h : Handle) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionWriteGrantExecution h)) :=
  Model.replayInHost _

end Unit7
