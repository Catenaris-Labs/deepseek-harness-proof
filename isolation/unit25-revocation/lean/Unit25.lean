import Model
import Lean.Data.Json

open Lean

namespace Unit25

abbrev FilePrincipal := Model.SessionPrincipal Unit

structure Access where
  viewerAdmitted : Bool

def revoke (_ : Access) : Access := ⟨false⟩

def canRead (access : Access) (caller : FilePrincipal) : Bool :=
  match caller with
  | .owner => true
  | .viewer _ => access.viewerAdmitted

inductive Reply | refused | bytes (content : String)
  deriving DecidableEq

def publish (access : Access) (caller : FilePrincipal) (content : String) : Reply :=
  if canRead access caller then .bytes content else .refused

theorem new_viewer_reads_are_refused_after_revocation (access : Access) :
    canRead (revoke access) (.viewer ()) = false := rfl

theorem pending_viewer_read_does_not_publish_after_revocation (access : Access) (bytes : String) :
    publish (revoke access) (.viewer ()) bytes = .refused := rfl

theorem revoking_the_viewer_preserves_owner_access (access : Access) (bytes : String) :
    publish (revoke access) .owner bytes = .bytes bytes := rfl

structure FileVersion where
  version : String
  bytes : String
  deriving FromJson

inductive MediaResult
  | redirect (version : String)
  | ok (body : List UInt8)
  deriving DecidableEq

def serveSnapshot (digest : List UInt8 → String) (requested : Option String)
    (snapshot : List UInt8) : MediaResult :=
  if requested = some (digest snapshot) then .ok snapshot else .redirect (digest snapshot)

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

/-- Authorized successful GET, projected to URL identity, redirect and bytes.
    The original path validates a metadata token before a separate body read. -/
def serveSeparateReads (requested : Option String) (metadataToken : String)
    (readBody : List UInt8) : MediaResult :=
  if requested = some metadataToken then .ok readBody else .redirect metadataToken

/-- A successful response must be addressable by the digest of its own bytes. -/
def UrlBindsBody (digest : List UInt8 → String) (url : Option String) : MediaResult → Prop
  | .redirect _ => True
  | .ok body => url = some (digest body)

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

def publishVersion (expected : String) (snapshot : FileVersion) : Reply :=
  if expected = snapshot.version then .bytes snapshot.bytes else .refused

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

inductive JobStatus | running | completed
  deriving DecidableEq

structure SessionJob extends Model.JobOutput JobStatus where
  id : Model.JobId

def complete (job : SessionJob) (text : String) : SessionJob :=
  if job.status = .running then { job with status := .completed, output := job.output ++ [text] }
  else job

def observeJob (access : Access) (caller : FilePrincipal) (job : SessionJob) : Option SessionJob :=
  if canRead access caller then some job else none

theorem revocation_only_removes_the_viewer's_job_observation (access : Access) (job : SessionJob) :
    observeJob (revoke access) (.viewer ()) job = none ∧
      observeJob (revoke access) .owner job = some job :=
  ⟨rfl, rfl⟩

theorem running_job_finishes_under_its_original_id (job : SessionJob) (text : String) (running : job.status = .running) :
    let final := complete job text
    final.id = job.id ∧ final.status = .completed ∧ final.output = job.output ++ [text] ∧
      complete final text = final := by
  simp [complete, running]

inductive AttachmentTransfer | pending (buffer : String) | sent (bytes : String) | cancelled
  deriving DecidableEq

def finishTransfer (access : Access) (caller : FilePrincipal) : AttachmentTransfer → AttachmentTransfer
  | .pending buffer => match publish access caller buffer with
    | .refused => .cancelled
    | .bytes bytes => .sent bytes
  | final => final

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

inductive RevocationScenario | attachment | snapshot | version | job
  deriving FromJson

structure AttachmentObservation where
  initiallyGranted : Bool
  newReadDenied : Bool
  pendingReadDenied : Bool
  ownerReadUnchanged : Bool
  deriving FromJson

structure SnapshotObservation where
  snapshot : String
  nextDownload : String
  newViewerReadDenied : Bool
  deriving FromJson

structure VersionObservation where
  status : Nat
  oldVersion : String
  freshVersion : String
  responseVersion : String
  body : String
  deriving FromJson

structure JobObservation where
  runningJobId : Model.JobId
  finalJobId : Model.JobId
  viewerBefore : List String
  oldStreamDenied : Bool
  newStreamDenied : Bool
  ownerFinalStatus : String
  ownerOutput : List String
  effects : Nat
  deriving FromJson

/-- An owner GET on a stable replacement snapshot follows at most one
    redirect in this model. Version tokens here come from the stimulus bytes. -/
structure VersionRead where
  requested : String
  file : FileVersion
  deriving FromJson

def followVersion (i : VersionRead) : List String × String × String :=
  let redirects := if publishVersion i.requested i.file == .refused then [i.file.version] else []
  (redirects, i.file.version, i.file.bytes)

theorem following_changed_version (v : FileVersion) (requested : String) (changed : requested ≠ v.version) :
    followVersion ⟨requested, v⟩ = ([v.version], v.version, v.bytes) := by
  simp [followVersion, publishVersion, changed]

structure Fixture where
  scenario : RevocationScenario
  initial : String
  replacement : String
  deriving FromJson

def checkAttachment (content : String) (out : AttachmentObservation) : Option String :=
  let initial : Access := ⟨true⟩
  let closed := revoke initial
  let buf := AttachmentTransfer.pending content
  if out.initiallyGranted == canRead initial (.viewer ()) && out.newReadDenied == !canRead closed (.viewer ()) &&
      out.pendingReadDenied == (finishTransfer closed (.viewer ()) buf == .cancelled) &&
      out.ownerReadUnchanged == (finishTransfer initial .owner buf == finishTransfer closed .owner buf) then none
  else some "revocation must block new and unsent attachment responses while preserving owner access"

def checkSnapshot (original replacement : String) (out : SnapshotObservation) : Option String :=
  let closed := revoke ⟨true⟩
  if finishTransfer closed .owner (.pending original) == .sent out.snapshot &&
      publish closed .owner replacement == .bytes out.nextDownload &&
      out.newViewerReadDenied == !canRead closed (.viewer ()) then none
  else some "the captured download changed, the next download used an old snapshot, or a viewer kept access"

def checkVersion (original replacement : String) (out : VersionObservation) : Option String :=
  if out.oldVersion = out.freshVersion then some "test fixture did not establish a new file version"
  else if [404, 409, 410, 412].contains out.status then none
  else if out.status ≠ 200 then some "unexpected response to a versioned read"
  else if [FileVersion.mk out.oldVersion original,
           FileVersion.mk out.freshVersion replacement].any
         (fun snapshot => publishVersion out.responseVersion snapshot == .bytes out.body) then none
  else some "the old version URL served bytes from another file version"

def checkJob (out : JobObservation) : Option String := do
  let job : SessionJob := ⟨⟨.running, ["U25_RUN"]⟩, out.runningJobId⟩
  let final := complete job "U25_END"
  if out.viewerBefore != job.output || !out.oldStreamDenied || !out.newStreamDenied then
    return "job observation authority did not end with the viewer grant"
  if out.finalJobId != final.id || out.ownerFinalStatus != "completed" || out.ownerOutput != final.output || out.effects != 1 then
    return "the original job did not complete once under its own identity"
  none

def decodeAndCheck {α : Type} [FromJson α] (check : α → Option String) (output : Json) : Option String :=
  match fromJson? output with
  | .ok out => check out
  | .error reason => some reason

def judgeFixture (i : Fixture) (output : Json) : Option String :=
  match i.scenario with
  | .attachment => decodeAndCheck (checkAttachment i.initial) output
  | .snapshot => decodeAndCheck (checkSnapshot i.initial i.replacement) output
  | .version => decodeAndCheck (checkVersion i.initial i.replacement) output
  | .job => decodeAndCheck checkJob output

/-- Compatibility with archived scenario-only judge requests. -/
def judge (scenario : RevocationScenario) := judgeFixture ⟨scenario, "Unit 25 initial bytes\n", "Unit 25 replacement bytes\n"⟩

def jobVisibility (events : List Bool) : List (Bool × Bool) :=
  events.map fun withdrawn =>
    let initial : Access := ⟨true⟩
    let access := if withdrawn then revoke initial else initial
    (canRead access .owner, canRead access (.viewer ()))


inductive TransferOp | capture | revokeShare | replace | finish | readAgain
  deriving FromJson
structure TransferPlan where
  owner : Bool
  initial : String
  replacement : String
  ops : List TransferOp
  deriving FromJson

def transferStages (i : TransferPlan) : List Json := Id.run do
  let mut permission : Access := ⟨true⟩
  let actor := if i.owner then Model.SessionPrincipal.owner else (.viewer ())
  let mut source := i.initial
  let mut transfer : AttachmentTransfer := .pending source
  let mut rows := #[]
  for op in i.ops do
    match op with
    | .capture => transfer := .pending source
    | .revokeShare => permission := revoke permission
    | .replace => source := i.replacement
    | .finish => transfer := finishTransfer permission actor transfer
    | .readAgain => transfer := finishTransfer permission actor (.pending source)
    let visible := match transfer with | .sent bytes => some bytes | _ => none
    rows := rows.push <| Json.mkObj [("visible",toJson visible),("source",toJson source),
      ("settled",toJson (match transfer with | .pending _ => false | _ => true)),
      ("viewerAllowed",toJson (canRead permission (.viewer ())))]
  return rows.toList


def producer (id : Model.JobId) : List Json :=
  let active : SessionJob := ⟨⟨.running, ["U25_RUN"]⟩, id⟩
  let showJob := fun access (job : SessionJob) => Json.mkObj [
    ("status",toJson (if job.status = .running then "running" else "completed")),("output",toJson job.output),
    ("viewer",toJson (observeJob access (.viewer ()) job).isSome),("id",toJson job.id)]
  [showJob ⟨true⟩ active,showJob (revoke ⟨true⟩) active,showJob (revoke ⟨true⟩) (complete active "U25_END")]

/-- A viewer reads while its grant remains active. -/
def sharedRefinement (access : Access) : Smh.FnRefinement
    (fun owner => Model.readShared owner access.viewerAdmitted) (canRead access) where
  input := fun p => match p with | .owner => true | .viewer _ => false
  output := id
  agrees := by
    intro x
    cases x <;> rfl

/-- A replacement preserves an in-flight response. A fresh open captures the
    current file; cold recovery drops the unfinished transport. -/
inductive MediaStep | replace (bs : List UInt8) | openUrl (url : Option String) | restart

def fileOp : MediaStep → Model.SessionOp
  | .replace bs => .fileEvent (.replace bs)
  | .openUrl url => .fileEvent (.openUrl url)
  | .restart => .restart

def mediaView (digest : List UInt8 → String) (s : Model.SessionState) :=
  (s.file.file, s.file.snapshot.map fun (url, bs) => serveSnapshot digest url bs)

def responseMachine (digest : List UInt8 → String) (initial : List UInt8 × Option MediaResult) :
    Smh.Machine (List UInt8 × Option MediaResult) MediaStep where
  init := initial
  step s
    | .replace bytes => (bytes,s.2)
    | .openUrl url => (s.1,some (serveSnapshot digest url s.1))
    | .restart => (s.1,none)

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
