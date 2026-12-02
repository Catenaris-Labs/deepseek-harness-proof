import Model
import Lean.Data.Json


/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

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

/-- Authorized successful GET, projected to URL identity, redirect and bytes.
    The original path validates a metadata token before a separate body read. -/
def serveSeparateReads (requested : Option String) (metadataToken : String)
    (readBody : List UInt8) : MediaResult :=
  if requested = some metadataToken then .ok readBody else .redirect metadataToken

/-- A successful response must be addressable by the digest of its own bytes. -/
def UrlBindsBody (digest : List UInt8 → String) (url : Option String) : MediaResult → Prop
  | .redirect _ => True
  | .ok body => url = some (digest body)

def publishVersion (expected : String) (snapshot : FileVersion) : Reply :=
  if expected = snapshot.version then .bytes snapshot.bytes else .refused

inductive JobStatus | running | completed
  deriving DecidableEq

structure SessionJob extends Model.JobOutput JobStatus where
  id : Model.JobId

def complete (job : SessionJob) (text : String) : SessionJob :=
  if job.status = .running then { job with status := .completed, output := job.output ++ [text] }
  else job

def observeJob (access : Access) (caller : FilePrincipal) (job : SessionJob) : Option SessionJob :=
  if canRead access caller then some job else none

inductive AttachmentTransfer | pending (buffer : String) | sent (bytes : String) | cancelled
  deriving DecidableEq

def finishTransfer (access : Access) (caller : FilePrincipal) : AttachmentTransfer → AttachmentTransfer
  | .pending buffer => match publish access caller buffer with
    | .refused => .cancelled
    | .bytes bytes => .sent bytes
  | final => final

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

/-- The original `2e39e70` versions a file by its metadata (`fs-local` `fsio.ts`,
`dev:ino:size:mtimeNs:ctimeNs`), not its content (issue 7). Device, inode and times differ per
run, so the comparison observes the token by its size. A requested content digest never
names that version, so every read is redirected to it. -/
def metadataVersion (f : FileVersion) : String := "metadata:" ++ toString f.bytes.utf8ByteSize

def followVersionOriginal (i : VersionRead) : List String × String × String :=
  let current := metadataVersion i.file
  ((if i.requested = current then [] else [current]), current, i.file.bytes)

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

end Unit25
