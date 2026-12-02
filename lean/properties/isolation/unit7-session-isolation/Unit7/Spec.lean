import Unit7.Proofs

/-! The rules of `spec/isolation/unit7-session-isolation.md` as theorems about the model.

`resolve` is the file policy a call resolves for a subject; `applyChange` registers or
revokes one extra-directory grant; `write` is one write under a resolved policy. The
original `2e39e70` and the fork `254a15c` agree on this unit: its comparison shows no
difference and no judge rejection on either. -/

open Lean

namespace Unit7.Spec

/-- S1: a grant belongs to its live Session: other Sessions are unaffected, a call with no
live Session gets only the shared directory, which is always writable. -/
theorem s1_isolated (s : SessionGrants) (sourceOwner : Owner) (subject : Subject) (changes : List Change)
    (other : ∀ c ∈ changes, subject.live ≠ some c.owner) :
    ∀ state ∈ replay s changes, resolve state sourceOwner subject = resolve s sourceOwner subject :=
  other_sessions_trace_unchanged s sourceOwner subject changes other

theorem s1_non_live (s : SessionGrants) (sourceOwner : Owner) (subject : Subject) (nonLive : subject.live = none) :
    (resolve s sourceOwner subject).extra = [.shared] ∧ writable (resolve s sourceOwner subject) .shared = true :=
  ⟨non_live_no_grant s sourceOwner subject nonLive, shared_always_writable s sourceOwner subject⟩

/-- S2: revoking the last grant denies; another active grant for the same directory keeps
it writable. -/
theorem s2_revoke (s : SessionGrants) (owner : Owner) (handle : Handle) (last : ∀ k, k ≠ handle → s.grants owner k = false) :
    writable (resolve (applyChange s ⟨owner, handle, false⟩) owner owner.subject) .extra = false :=
  last_revocation_denies s owner handle last

theorem s2_other_kept (s : SessionGrants) (owner : Owner) (removed kept : Handle) (distinct : kept ≠ removed)
    (active : s.grants owner kept = true) :
    writable (resolve (applyChange s ⟨owner, removed, false⟩) owner owner.subject) .extra = true :=
  other_registration_remains s owner removed kept distinct active

/-- S3: a resolved policy is a snapshot; later grants and revocations leave it as it was. -/
theorem s3_snapshot (s : SessionGrants) (changes : List Change) : ∀ state ∈ replay s changes, state.retained = s.retained :=
  retained_policy_unchanged s changes

/-- S4: a write outside the call's workspace and granted directories is denied with
`FS_SANDBOX_DENIED` and leaves the file as it was. -/
theorem s4_denied (policy : Policy) (root : Root) (before : String) (denied : writable policy root = false) :
    write policy root before = ("FS_SANDBOX_DENIED", before) := denied_preserves_content policy root before denied

end Unit7.Spec
