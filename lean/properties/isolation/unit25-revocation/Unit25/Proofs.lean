import Unit25.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit25

theorem new_viewer_reads_are_refused_after_revocation (access : Access) :
    canRead (revoke access) (.viewer ()) = false := rfl

theorem pending_viewer_read_does_not_publish_after_revocation (access : Access) (bytes : String) :
    publish (revoke access) (.viewer ()) bytes = .refused := rfl

theorem revoking_the_viewer_preserves_owner_access (access : Access) (bytes : String) :
    publish (revoke access) .owner bytes = .bytes bytes := rfl

theorem successful_media_get_binds_its_url_to_its_exact_body
    (digest : List UInt8 → String) (requested : Option String) (snapshot body : List UInt8) :
    serveSnapshot digest requested snapshot = .ok body ↔
      requested = some (digest body) ∧ body = snapshot := by
  by_cases h : requested = some (digest snapshot)
  · simp [serveSnapshot, h, eq_comm]
    exact congrArg digest
  · simp [serveSnapshot, h]
    intro matched eq
    exact h (eq ▸ matched)

theorem old_media_url_redirects_without_replacement_bytes
    (digest : List UInt8 → String) (old replacement : List UInt8)
    (different : digest old ≠ digest replacement) :
    serveSnapshot digest (some (digest old)) replacement = .redirect (digest replacement) ∧
      serveSnapshot digest (some (digest replacement)) replacement = .ok replacement := by
  simp [serveSnapshot, different]

theorem snapshot_binds_but_split_read_can_violate (digest : List UInt8 → String)
    (old fresh : List UInt8) (different : digest old ≠ digest fresh) :
    (∀ url bytes, UrlBindsBody digest url (serveSnapshot digest url bytes)) ∧
    ∃ url body, serveSeparateReads url (digest old) fresh = .ok body ∧
      ¬ UrlBindsBody digest url (.ok body) := by
  constructor
  · intro url bytes
    unfold serveSnapshot
    split <;> simp_all [UrlBindsBody]
  · exact ⟨some (digest old), fresh, by simp [serveSeparateReads],
           by simpa [UrlBindsBody] using different⟩

/-- If replacement precedes even the metadata lookup, the original handler
    redirects too. Following the new URL here assumes no further replacement. -/
theorem stable_replacement_redirects_in_both (digest : List UInt8 → String)
    (old fresh : List UInt8) (different : digest old ≠ digest fresh) :
    let oldUrl := some (digest old)
    let newUrl := some (digest fresh)
    serveSeparateReads oldUrl (digest fresh) fresh = .redirect (digest fresh) ∧
    serveSeparateReads newUrl (digest fresh) fresh = .ok fresh ∧
    serveSnapshot digest oldUrl fresh = .redirect (digest fresh) ∧
    serveSnapshot digest newUrl fresh = .ok fresh := by
  simp [serveSeparateReads, serveSnapshot, different]

/-- No injectivity assumption on the digest: each successful response is
    consistent with its own URL even across two different reads. -/
theorem two_snapshot_reads_at_same_url (digest : List UInt8 → String) (url : Option String)
    (a b x y : List UInt8) (first : serveSnapshot digest url a = .ok x)
    (second : serveSnapshot digest url b = .ok y) : digest x = digest y := by
  have hx := (successful_media_get_binds_its_url_to_its_exact_body ..).mp first
  have hy := (successful_media_get_binds_its_url_to_its_exact_body ..).mp second
  exact Option.some.inj (hx.1.symm.trans hy.1)

theorem version_matching_snapshot_returns_its_own_bytes (snapshot : FileVersion) :
    publishVersion snapshot.version snapshot = .bytes snapshot.bytes := by
  simp [publishVersion]

theorem file_replacement_cannot_be_returned_under_an_old_version
    (old replacement : FileVersion) (changed : old.version ≠ replacement.version) :
    publishVersion old.version replacement = .refused := by
  simp [publishVersion, changed]

theorem captured_snapshot_survives_path_replacement (old replacement : FileVersion) (access : Access) :
    publish (revoke access) .owner old.bytes = .bytes old.bytes ∧
      publishVersion replacement.version replacement = .bytes replacement.bytes :=
  ⟨rfl, version_matching_snapshot_returns_its_own_bytes replacement⟩

theorem revocation_only_removes_the_viewer's_job_observation (access : Access) (job : SessionJob) :
    observeJob (revoke access) (.viewer ()) job = none ∧
      observeJob (revoke access) .owner job = some job :=
  ⟨rfl, rfl⟩

theorem running_job_finishes_under_its_original_id (job : SessionJob) (text : String) (running : job.status = .running) :
    let final := complete job text
    final.id = job.id ∧ final.status = .completed ∧ final.output = job.output ++ [text] ∧
      complete final text = final := by
  simp [complete, running]

theorem revocation_before_and_after_delivery (bytes : String) :
    let admitted : Access := ⟨true⟩
    let pending := AttachmentTransfer.pending bytes
    finishTransfer (revoke admitted) (.viewer ()) pending = .cancelled ∧
    finishTransfer (revoke admitted) (.viewer ()) (finishTransfer admitted (.viewer ()) pending) = .sent bytes :=
  ⟨rfl, rfl⟩

theorem completing_job_after_revocation_has_separate_observers
    (access : Access) (job : SessionJob) (text : String) :
    observeJob (revoke access) .owner (complete job text) = some (complete job text) ∧
    observeJob (revoke access) (.viewer ()) (complete job text) = none := ⟨rfl, rfl⟩

theorem following_changed_version (v : FileVersion) (requested : String) (changed : requested ≠ v.version) :
    followVersion ⟨requested, v⟩ = ([v.version], v.version, v.bytes) := by
  simp [followVersion, publishVersion, changed]

/-- A viewer reads while its grant remains active. -/
def sharedRefinement (access : Access) : Smh.FnRefinement
    (fun owner => Model.readShared owner access.viewerAdmitted) (canRead access) where
  input := fun p => match p with | .owner => true | .viewer _ => false
  output := id
  agrees := by
    intro x
    cases x <;> rfl

def responseRefinement (digest : List UInt8 → String) (s : Model.SessionState) : Smh.Refinement
    (Model.sessionProtocol s fileOp) (responseMachine digest (mediaView digest s)) where
  state := mediaView digest
  event := some
  init := rfl
  step _ e := by cases e <;> rfl

theorem session_response_uses_captured_version (s : Model.SessionState) (digest : List UInt8 → String)
    (url : Option String) (newFile body : List UInt8)
    (sent : (mediaView digest ((Model.sessionProtocol s fileOp).run [.openUrl url,.replace newFile])).2 =
      some (.ok body)) : url = some (digest body) ∧ body = s.file.file := by
  exact (successful_media_get_binds_its_url_to_its_exact_body ..).mp (Option.some.inj sent)

/-- Project *all* events of one session. Other calls, approvals and inbox
    operations leave both the versioned path and the in-flight response intact. -/
def fileProjection (digest : List UInt8 → String) : Smh.Refinement Model.sessionMachine
    (responseMachine digest (mediaView digest {})) where
  state := mediaView digest
  event
    | .fileEvent (.openUrl url) => some (.openUrl url)
    | .fileEvent (.replace bs) => some (.replace bs)
    | .restart => some .restart
    | _ => none
  init := rfl
  step s e := by
    cases e <;> simp [Model.sessionMachine, Model.sessionStep, Model.insertRun, Model.updateRun,
      Model.transferMachine, Model.dispatchSession, Model.admitSessionBatch, mediaView, responseMachine]
    all_goals split <;> simp

def routedFileRefinement (digest : List UInt8 → String) (sid : Model.SessionId) : Smh.Refinement
    Model.hostJournal (responseMachine digest (mediaView digest {})) :=
  (Model.journalProjection sid).trans (fileProjection digest)

theorem responseRefinementMixed (digest : List UInt8 → String) (s : Model.SessionState) :
    Model.transferSlice.Tracks ((responseRefinement digest s).state) :=
  Model.transferSlice.tracks _ (fun _ => rfl)

private def responseRefinementDecoder (digest : List UInt8 → String) (s : Model.SessionState) : Model.DecoderFor (responseRefinement digest s) where
  read
    | .fileEvent (.replace bs) => some (.replace bs)
    | .fileEvent (.openUrl url) => some (.openUrl url)
    | .restart => some .restart
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all [fileOp] <;> grind
  covers := by intro x; cases x <;> simp [fileOp]

def responseRefinementExecution (digest : List UInt8 → String) (s : Model.SessionState) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution Model.transferSlice (responseRefinement digest s) (responseRefinementDecoder digest s)) :=
  Model.protocolExecutionProjection Model.transferSlice (responseRefinement digest s) (responseRefinementMixed digest s) (responseRefinementDecoder digest s)

theorem responseRefinementInHost (digest : List UInt8 → String) (s : Model.SessionState) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (responseRefinementExecution digest s)) :=
  Model.replayInHost _

end Unit25
