import Unit25.Proofs

/-! The rules of `spec/isolation/unit25-revocation.md` as theorems about the model.

Revocation is `revoke` with `publish`, `finishTransfer` and `observeJob`; jobs are
`complete`. An owner's read of a versioned file link is `followVersionOriginal` for the
original `2e39e70` (versions from metadata) and `followVersion` for the fork `254a15c`
(versions from content, the `fixed` variant). Where the original breaks a rule the theorem
is its negation with the counterexample, two files of one size, which the component
comparison `--version` and the Chrome case reproduce on the real Host. -/

open Lean

namespace Unit25.Spec

/-- V1: with versions named by an injective content digest, a link naming the file's
current content is served without a redirect, and a final version names one content: two
reads that end at the same version return the same bytes. -/
def V1 (follow : VersionRead → List String × String × String) : Prop :=
  ∀ digest : String → String, Function.Injective digest →
    (∀ f : FileVersion, f.version = digest f.bytes → (follow ⟨digest f.bytes, f⟩).1 = []) ∧
    (∀ f g : FileVersion, f.version = digest f.bytes → g.version = digest g.bytes →
      ∀ r s, (follow ⟨r, f⟩).2.1 = (follow ⟨s, g⟩).2.1 → (follow ⟨r, f⟩).2.2 = (follow ⟨s, g⟩).2.2)

theorem v1_fixed : V1 followVersion := by
  intro digest inj
  refine ⟨fun f hf => ?_, fun f g hf hg r s same => ?_⟩
  · simp [followVersion, publishVersion, hf]
  · simp only [followVersion] at same ⊢
    exact inj (hf.symm.trans (same.trans hg))

/-- V1 fails on the original (issue 7): a content link is always redirected to the metadata
version, and two files of one size share that version while their bytes differ. -/
theorem v1_original_fails : ¬ V1 followVersionOriginal := by
  intro h
  have := (h id (fun _ _ e => e)).2 ⟨"ab", "ab"⟩ ⟨"cd", "cd"⟩ rfl rfl "ab" "cd" (by decide)
  simp [followVersionOriginal] at this

theorem v1_original_redirects (f : FileVersion) (requested : String)
    (named : requested ≠ metadataVersion f) :
    followVersionOriginal ⟨requested, f⟩ = ([metadataVersion f], metadataVersion f, f.bytes) := by
  simp [followVersionOriginal, named]

/-- V2: after revocation a viewer's new reads are refused, an unsent attachment is
cancelled, and the owner keeps access. -/
theorem v2_revocation (access : Access) (bytes : String) :
    publish (revoke access) (.viewer ()) bytes = .refused ∧
      finishTransfer (revoke ⟨true⟩) (.viewer ()) (.pending bytes) = .cancelled ∧
      publish (revoke access) .owner bytes = .bytes bytes :=
  ⟨rfl, rfl,
    revoking_the_viewer_preserves_owner_access access bytes⟩

/-- V3: revocation only removes the viewer's view of a job; the job finishes under its own
ID, once. -/
theorem v3_job (access : Access) (job : SessionJob) (text : String) (running : job.status = .running) :
    observeJob (revoke access) .owner job = some job ∧ observeJob (revoke access) (.viewer ()) job = none ∧
      (complete job text).id = job.id ∧ (complete job text).status = .completed ∧
      complete (complete job text) text = complete job text :=
  ⟨rfl, rfl, (running_job_finishes_under_its_original_id job text running).1,
    (running_job_finishes_under_its_original_id job text running).2.1,
    (running_job_finishes_under_its_original_id job text running).2.2.2⟩

end Unit25.Spec
