import Lean.Data.Json

open Lean

namespace Unit25

inductive Principal | owner | viewer
  deriving DecidableEq

structure Access where
  viewerAdmitted : Bool

def revoke (_ : Access) : Access := ⟨false⟩

def canRead (access : Access) (caller : Principal) : Bool :=
  match caller with
  | .owner => true
  | .viewer => access.viewerAdmitted

inductive Reply | refused | bytes (content : String)
  deriving DecidableEq

def publish (access : Access) (caller : Principal) (content : String) : Reply :=
  if canRead access caller then .bytes content else .refused

theorem new_viewer_reads_are_refused_after_revocation (access : Access) :
    canRead (revoke access) .viewer = false := rfl

theorem pending_viewer_read_does_not_publish_after_revocation (access : Access) (bytes : String) :
    publish (revoke access) .viewer bytes = .refused := rfl

theorem revoking_the_viewer_preserves_owner_access (access : Access) (bytes : String) :
    publish (revoke access) .owner bytes = .bytes bytes := rfl

structure FileVersion where
  version : String
  bytes : String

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

structure Job where
  id : String
  status : JobStatus
  output : List String

def complete (job : Job) (text : String) : Job :=
  if job.status = .running then { job with status := .completed, output := job.output ++ [text] }
  else job

def observeJob (access : Access) (caller : Principal) (job : Job) : Option Job :=
  if canRead access caller then some job else none

theorem revocation_only_removes_the_viewer's_job_observation (access : Access) (job : Job) :
    observeJob (revoke access) .viewer job = none ∧
      observeJob (revoke access) .owner job = some job :=
  ⟨rfl, rfl⟩

theorem running_job_finishes_under_its_original_id (job : Job) (text : String) (running : job.status = .running) :
    let final := complete job text
    final.id = job.id ∧ final.status = .completed ∧ final.output = job.output ++ [text] ∧
      complete final text = final := by
  simp [complete, running]

inductive Transfer | pending (buffer : String) | sent (bytes : String) | cancelled
  deriving DecidableEq

def finishTransfer (access : Access) (caller : Principal) : Transfer → Transfer
  | .pending buffer => match publish access caller buffer with
    | .refused => .cancelled
    | .bytes bytes => .sent bytes
  | final => final

theorem revocation_before_and_after_delivery (bytes : String) :
    let admitted : Access := ⟨true⟩
    let pending := Transfer.pending bytes
    finishTransfer (revoke admitted) .viewer pending = .cancelled ∧
    finishTransfer (revoke admitted) .viewer (finishTransfer admitted .viewer pending) = .sent bytes :=
  ⟨rfl, rfl⟩

theorem completing_job_after_revocation_has_separate_observers
    (access : Access) (job : Job) (text : String) :
    observeJob (revoke access) .owner (complete job text) = some (complete job text) ∧
    observeJob (revoke access) .viewer (complete job text) = none := ⟨rfl, rfl⟩

inductive Scenario | attachment | snapshot | version | job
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
  runningJobId : String
  finalJobId : String
  viewerBefore : List String
  oldStreamDenied : Bool
  newStreamDenied : Bool
  ownerFinalStatus : String
  ownerOutput : List String
  effects : Nat
  deriving FromJson

def checkAttachment (out : AttachmentObservation) : Option String :=
  if out.initiallyGranted && out.newReadDenied && out.pendingReadDenied && out.ownerReadUnchanged then none
  else some "revocation must block new and unsent attachment responses while preserving owner access"

def checkSnapshot (out : SnapshotObservation) : Option String :=
  if out.snapshot = "Unit 25 initial bytes\n" && out.nextDownload = "Unit 25 replacement bytes\n" && out.newViewerReadDenied then none
  else some "the captured download changed, the next download used an old snapshot, or a viewer kept access"

def checkVersion (out : VersionObservation) : Option String :=
  if out.oldVersion = out.freshVersion then some "test fixture did not establish a new file version"
  else if [404, 409, 410, 412].contains out.status then none
  else if out.status ≠ 200 then some "unexpected response to a versioned read"
  else if out.responseVersion = out.oldVersion && out.body = "Unit 25 initial bytes\n" then none
  else if out.responseVersion = out.freshVersion && out.body = "Unit 25 replacement bytes\n" then none
  else some "the old version URL served bytes from another file version"

def checkJob (out : JobObservation) : Option String := do
  let job : Job := ⟨out.runningJobId, .running, ["U25_RUN"]⟩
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

def judge (scenario : Scenario) (output : Json) : Option String :=
  match scenario with
  | .attachment => decodeAndCheck checkAttachment output
  | .snapshot => decodeAndCheck checkSnapshot output
  | .version => decodeAndCheck checkVersion output
  | .job => decodeAndCheck checkJob output

end Unit25
