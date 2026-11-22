import Lean.Data.Json

open Lean

namespace Unit24

inductive Principal
  | owner
  | viewer (subject : String)
  deriving DecidableEq

structure Approval where
  peer : String
  event : String
  allowed : Bool := false
  executions : Nat := 0
  deriving DecidableEq

structure Reply where
  principal : Principal
  mayAnswer : Bool
  peer : String
  event : String

def allowOnce (pending : Approval) (reply : Reply) : Approval :=
  if reply.principal = .owner ∧ reply.mayAnswer = true ∧
    pending.peer = reply.peer ∧ pending.event = reply.event ∧ pending.allowed = false then
    { pending with allowed := true, executions := pending.executions + 1 }
  else pending

theorem viewer_reply_leaves_approval_and_executions_unchanged
    (pending : Approval) (subject peer event : String) (mayAnswer : Bool) :
    allowOnce pending ⟨.viewer subject, mayAnswer, peer, event⟩ = pending := by
  simp [allowOnce]

theorem approval_reply_needs_interaction_authority (pending : Approval) (peer event : String) :
    allowOnce pending ⟨.owner, false, peer, event⟩ = pending := by
  simp [allowOnce]

theorem owner_reply_is_bound_to_the_issuing_peer
    (pending : Approval) (peer event : String) (other : pending.peer ≠ peer) :
    allowOnce pending ⟨.owner, true, peer, event⟩ = pending := by
  simp [allowOnce, other]

theorem owner_reply_is_bound_to_the_issuing_event
    (pending : Approval) (peer event : String) (other : pending.event ≠ event) :
    allowOnce pending ⟨.owner, true, peer, event⟩ = pending := by
  simp [allowOnce, other]

def ownerReply (pending : Approval) : Reply := ⟨.owner, true, pending.peer, pending.event⟩

theorem bound_owner_reply_runs_once (pending : Approval) (waiting : pending.allowed = false) :
    let settled := allowOnce pending (ownerReply pending)
    settled.allowed = true ∧ settled.executions = pending.executions + 1 ∧
      allowOnce settled (ownerReply pending) = settled := by
  simp [allowOnce, ownerReply, waiting]

structure FileDelivery where
  bytes : String
  timelineShared : Bool

def mayReadTimeline (caller : Principal) (file : FileDelivery) : Bool :=
  match caller with
  | .owner => true
  | .viewer _ => file.timelineShared

inductive FileRoute | stat | read | readBytes | media
  deriving DecidableEq

inductive FileResponse | denied | metadata | contents (bytes : String)
  deriving DecidableEq

def fileResponse (route : FileRoute) (caller : Principal) (file : FileDelivery) : FileResponse :=
  match caller, route with
  | .owner, .stat => .metadata
  | .owner, _ => .contents file.bytes
  | .viewer _, _ => .denied

theorem viewer_cannot_use_owner_file_routes (file : FileDelivery) (subject : String) (route : FileRoute) :
    fileResponse route (.viewer subject) file = .denied := by
  rfl

theorem viewer_file_response_is_independent_of_file_content
    (a b : FileDelivery) (subject : String) (route : FileRoute) :
    fileResponse route (.viewer subject) a = fileResponse route (.viewer subject) b := by
  rfl

theorem sharing_the_transcript_does_not_grant_a_download (subject bytes : String) :
    mayReadTimeline (.viewer subject) ⟨bytes, true⟩ = true ∧
      fileResponse .readBytes (.viewer subject) ⟨bytes, true⟩ = .denied := by
  exact ⟨rfl, rfl⟩

theorem owner_download_returns_the_original_bytes (file : FileDelivery) :
    fileResponse .readBytes .owner file = .contents file.bytes ∧
      fileResponse .media .owner file = .contents file.bytes := by
  exact ⟨rfl, rfl⟩

inductive Scenario | approval | download
  deriving FromJson

structure ApprovalObservation where
  viewerSessionReadable : Bool
  viewerHasApprovalAction : Bool
  viewerReplyAccepted : Bool
  decisionsBeforeOwner : List String
  effectsBeforeOwner : Nat
  ownerReplyAccepted : Bool
  finalDecisions : List String
  finalEffects : Nat
  deriving FromJson

structure DownloadObservation where
  viewerSessionReadable : Bool
  ownerDownloaded : String
  ownerMedia : String
  viewerFileResponses : List String
  viewerReceivedBytes : Bool
  deriving FromJson

def decisions (state : Approval) : List String :=
  if state.allowed then ["allowed-once"] else []

def checkApproval (out : ApprovalObservation) : Option String := do
  let pending : Approval := { peer := "owner", event := "pending" }
  let afterViewer := allowOnce pending ⟨.viewer "viewer", true, pending.peer, pending.event⟩
  let afterOwner := allowOnce afterViewer (ownerReply pending)
  if !out.viewerSessionReadable || out.viewerHasApprovalAction || out.viewerReplyAccepted then
    return "the viewer lacked its read grant or obtained an approval interaction"
  if out.decisionsBeforeOwner != decisions afterViewer || out.effectsBeforeOwner != afterViewer.executions then
    return "the viewer reply changed the approval or executed the tool"
  if !out.ownerReplyAccepted || out.finalDecisions != decisions afterOwner || out.finalEffects != afterOwner.executions then
    return "the owner could not settle the original approval exactly once"
  none

def responseKind : FileResponse → String
  | .denied => "denied"
  | .metadata => "metadata"
  | .contents _ => "contents"

def checkDownload (out : DownloadObservation) : Option String := do
  let file : FileDelivery := ⟨"Unit 24 original delivery bytes\n", true⟩
  let viewer := Principal.viewer "viewer"
  let routes : List FileRoute := [.stat, .read, .readBytes, .media, .media, .media, .media]
  if out.viewerSessionReadable != mayReadTimeline viewer file then
    return "the admitted viewer could not read the shared timeline"
  if fileResponse .readBytes .owner file != .contents out.ownerDownloaded ||
     fileResponse .media .owner file != .contents out.ownerMedia then
    return "the owner did not receive the original delivery bytes"
  if out.viewerFileResponses != routes.map (fun route => responseKind (fileResponse route viewer file)) ||
     out.viewerReceivedBytes then
    return "the viewer obtained file metadata or content"
  none

def judge (scenario : Scenario) (output : Json) : Option String :=
  match scenario with
  | .approval =>
    match fromJson? output with
    | .ok obs => checkApproval obs
    | .error reason => some reason
  | .download =>
    match fromJson? output with
    | .ok obs => checkDownload obs
    | .error reason => some reason

end Unit24
