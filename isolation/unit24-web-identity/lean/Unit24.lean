import Model
import Lean.Data.Json

open Lean

namespace Unit24

abbrev LoginPrincipal := Model.SessionPrincipal String

structure PeerApproval where
  peer : String
  event : String
  allowed : Bool := false
  executions : Nat := 0
  deriving DecidableEq

structure Reply where
  principal : LoginPrincipal
  mayAnswer : Bool
  peer : String
  event : String

def allowOnce (pending : PeerApproval) (reply : Reply) : PeerApproval :=
  if reply.principal = .owner ∧ reply.mayAnswer = true ∧
    pending.peer = reply.peer ∧ pending.event = reply.event ∧ pending.allowed = false then
    { pending with allowed := true, executions := pending.executions + 1 }
  else pending

theorem viewer_reply_leaves_approval_and_executions_unchanged
    (pending : PeerApproval) (subject peer event : String) (mayAnswer : Bool) :
    allowOnce pending ⟨.viewer subject, mayAnswer, peer, event⟩ = pending := by
  simp [allowOnce]

theorem approval_reply_needs_interaction_authority (pending : PeerApproval) (peer event : String) :
    allowOnce pending ⟨.owner, false, peer, event⟩ = pending := by
  simp [allowOnce]

theorem owner_reply_is_bound_to_the_issuing_peer
    (pending : PeerApproval) (peer event : String) (other : pending.peer ≠ peer) :
    allowOnce pending ⟨.owner, true, peer, event⟩ = pending := by
  simp [allowOnce, other]

theorem owner_reply_is_bound_to_the_issuing_event
    (pending : PeerApproval) (peer event : String) (other : pending.event ≠ event) :
    allowOnce pending ⟨.owner, true, peer, event⟩ = pending := by
  simp [allowOnce, other]

def ownerReply (pending : PeerApproval) : Reply := ⟨.owner, true, pending.peer, pending.event⟩

theorem bound_owner_reply_runs_once (pending : PeerApproval) (waiting : pending.allowed = false) :
    let settled := allowOnce pending (ownerReply pending)
    settled.allowed = true ∧ settled.executions = pending.executions + 1 ∧
      allowOnce settled (ownerReply pending) = settled := by
  simp [allowOnce, ownerReply, waiting]

structure FileDelivery where
  bytes : String
  timelineShared : Bool

def mayReadTimeline (caller : LoginPrincipal) (file : FileDelivery) : Bool :=
  match caller with
  | .owner => true
  | .viewer _ => file.timelineShared

inductive FileRoute | stat | read | readBytes | media
  deriving DecidableEq

inductive FileResponse | denied | metadata | contents (bytes : String)
  deriving DecidableEq

def fileResponse (route : FileRoute) (caller : LoginPrincipal) (file : FileDelivery) : FileResponse :=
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

inductive IdentityBoundaryScenario | approval | download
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

def decisions (state : PeerApproval) : List String :=
  if state.allowed then ["allowed-once"] else []

def checkApproval (out : ApprovalObservation) : Option String := do
  let pending : PeerApproval := { peer := "owner", event := "pending" }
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
  let viewer := Model.SessionPrincipal.viewer "viewer"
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

def judge (scenario : IdentityBoundaryScenario) (output : Json) : Option String :=
  match scenario with
  | .approval =>
    match fromJson? output with
    | .ok obs => checkApproval obs
    | .error reason => some reason
  | .download =>
    match fromJson? output with
    | .ok obs => checkDownload obs
    | .error reason => some reason

structure PolicyInput where
  owner : Bool
  shared : Bool
  deriving FromJson

def policyView (i : PolicyInput) : Json :=
  let who := if i.owner then Model.SessionPrincipal.owner else .viewer "reader"
  let f : FileDelivery := ⟨"bytes",i.shared⟩
  let a : PeerApproval := ⟨"peer","event",false,0⟩
  let reply := allowOnce a ⟨who,true,"peer","event"⟩
  Json.mkObj [("timeline", toJson (mayReadTimeline who f)), ("answer",toJson reply.allowed),
    ("files",toJson ([FileRoute.stat,.read,.readBytes].map fun r => fileResponse r who f != .denied))]


/-- A timeline grant and observing it do not deliver an approval decision. -/
def ownerStages (actions : List Bool) : List Json := Id.run do
  let mut state : PeerApproval := ⟨"owner","original",false,0⟩
  let mut rows := #[]
  for answer in actions do
    if answer then state := allowOnce state (ownerReply state)
    rows := rows.push <| Json.mkObj [("decisions",toJson (decisions state)),("effects",toJson state.executions)]
  return rows.toList


inductive RequestOp | share | unshare | inspectOwner | inspectViewer
  deriving FromJson
/-- Once a principal has been identified, the timeline, decision RPC and
exact file route have independently observable admission decisions. -/
def routeSteps (ops : List RequestOp) : List Json := Id.run do
  let mut shared := false
  let mut entered := 0
  let mut frames := #[]
  for op in ops do
    match op with
    | .share => shared := true
    | .unshare => shared := false
    | _ => pure ()
    let owner := match op with | .inspectOwner => true | _ => false
    let actor := if owner then Model.SessionPrincipal.owner else .viewer "reader"
    let file : FileDelivery := ⟨"sample",shared⟩
    let allowFile := fileResponse .media actor file == .contents "sample"
    let status := if allowFile then 200 else 403
    let requested := match op with | .inspectOwner | .inspectViewer => true | _ => false
    if requested && allowFile then entered := entered + 2
    let statuses : List Nat := if requested then [status,status] else []
    let bodies : List (Option String) := if !requested then [] else
      match fileResponse .media actor file with
      | .contents bytes => [some bytes,some ""]
      | _ => [none,none]
    frames := frames.push <| Json.mkObj [("timeline",toJson (mayReadTimeline actor file)),("fileBodies",toJson bodies),
      ("status",toJson statuses),("handlerVisits",toJson entered)]
  return frames.toList

inductive InteractionOp | inspectReader | approveOriginal
  deriving FromJson

def interactionSteps (ops : List InteractionOp) : List Json := Id.run do
  let mut a : PeerApproval := ⟨"owner","original",false,0⟩
  let mut rows := #[]
  for op in ops do
    let previous := a
    let owner := match op with | .approveOriginal => true | _ => false
    a := allowOnce a (if owner then ownerReply a else ⟨.viewer "reader",false,"",""⟩)
    rows := rows.push <| Json.mkObj [("receipt",toJson (if owner then "ok" else "gateway/invocation-unavailable")),
      ("pending",toJson (if a.allowed then 0 else 1)),("decisions",toJson (decisions a)),
      ("changed",toJson (a != previous))]
  return rows.toList

def webFiles (bytes : String) : Json :=
  let f := FileDelivery.mk bytes true
  let reader := Model.SessionPrincipal.viewer "reader"
  let routes := [FileRoute.stat, .read, .readBytes, .media, .media, .media, .media]
  let content := fun r => match fileResponse r .owner f with
    | .contents text => some text | _ => none
  Json.mkObj [("timeline", toJson (mayReadTimeline reader f)),
    ("download", toJson (content .readBytes)), ("media", toJson (content .media)),
    ("reader", toJson (routes.map fun r => responseKind (fileResponse r reader f)))]

inductive PeerOp | passive | otherPeer | first | second
  deriving FromJson, DecidableEq

def peerDecisions (ops : List PeerOp) : List Json := Id.run do
  let mut first : PeerApproval := ⟨"owner", "first", false, 0⟩
  let mut second : PeerApproval := ⟨"owner", "second", false, 0⟩
  let mut rows := #[]
  for op in ops do
    let reply := Reply.mk .owner (op != .passive)
      (if op == .otherPeer then "other" else "owner")
      (if op == .second then "second" else "first")
    first := allowOnce first reply
    second := allowOnce second reply
    rows := rows.push <| Json.mkObj [("receipt",toJson (op != .passive && op != .otherPeer)),
      ("decisions",toJson [decisions first, decisions second])]
  return rows.toList

/-- An owner sees its timeline; viewer access follows the share. -/
def sharedRefinement (f : FileDelivery) : Smh.FnRefinement
    (fun owner => Model.readShared owner f.timelineShared) (fun p => mayReadTimeline p f) where
  input := fun p => match p with | .owner => true | .viewer _ => false
  output := id
  agrees := by
    intro x
    cases x <;> rfl

/-- The projection keeps the issuing peer and event so a new transport cannot
    reuse the owner's first answer. The guarded operation is the ordinary allow reply. -/
def replyKeyRefinement (initial : PeerApproval) : Smh.Refinement
    (⟨initial,allowOnce⟩ : Smh.Machine PeerApproval Reply)
    (Model.addressedReceipt (initial.peer,initial.event,initial.allowed)) where
  state s := (s.peer,s.event,s.allowed)
  event r := if r.principal = .owner ∧ r.mayAnswer then some (r.peer,r.event) else none
  init := rfl
  step s r := by
    cases principal : r.principal <;> cases access : r.mayAnswer <;>
      by_cases peer : s.peer = r.peer <;> by_cases event : s.event = r.event <;> cases old : s.allowed <;>
      simp [Model.addressedReceipt,allowOnce,principal,access,peer,event,old]

def sessionTrace (k : Model.CardOccurrence) (initial : PeerApproval) : Smh.Refinement Model.observedSession
    (Model.addressedReceipt (initial.peer,initial.event,initial.allowed)) :=
  Model.observeUnit (replyKeyRefinement initial) (Model.onSurface k fun
    | .peerReply peer id owner allowed => some ⟨if owner then .owner else .viewer peer,allowed,peer,id.raw⟩
    | _ => none)

/-- Track replays of this peer's allow reply from an arbitrary gateway state.
    The first accepted reply closes the actual ask as well as saving the receipt. -/
def sessionPeerReceipt (initial : Model.SessionState) (k : Model.CardOccurrence) (peer : String)
    (id : Model.ApprovalId) : Smh.Refinement
    (Model.sessionProtocol initial (fun capable => .signal k (.peerReply peer id true capable)))
    (⟨(Model.eligiblePeer initial k peer id, (initial.surfaces k).peerReceipts.contains (peer,id)),
      fun (st : Bool × Bool) (answer : Bool) => (st.1 && !answer, st.2 || (st.1 && answer))⟩ :
      Smh.Machine (Bool × Bool) Bool) where
  state s := (Model.eligiblePeer s k peer id,(s.surfaces k).peerReceipts.contains (peer,id))
  event := some
  init := rfl
  step s answer := by
    dsimp only [Model.sessionProtocol]
    cases answer with
    | false =>
      rw [Model.rejected_signal_stutters s k _ (by simp)]
      simp
    | true =>
      cases h : Model.eligiblePeer s k peer id with
      | false =>
        rw [Model.rejected_signal_stutters s k _ (by simp [h])]
        simp [h]
      | true =>
        simp only [Model.sessionStep,Model.applySignal,Model.decidePeer,Model.acceptsSignal,
          Bool.true_and,h,ite_true,Model.surfaceStep]
        simp [Model.eligiblePeer,Model.putAt,Model.liveOccurrence]

theorem sessionPeerReceiptMixed (initial : Model.SessionState) (k : Model.CardOccurrence) (peer : String)
    (id : Model.ApprovalId) :
    (Model.surfaceSlice k).Tracks ((sessionPeerReceipt initial k peer id).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

private def sessionPeerReceiptDecoder (initial : Model.SessionState) (k : Model.CardOccurrence) (peer : String)
    (id : Model.ApprovalId) : Model.DecoderFor (sessionPeerReceipt initial k peer id) where
  read
    | .signal j (.peerReply who asked true val) => if j = k ∧ who = peer ∧ asked = id then some val else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; simp

def sessionPeerReceiptExecution (initial : Model.SessionState) (k : Model.CardOccurrence) (peer : String)
    (id : Model.ApprovalId) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution (Model.surfaceSlice k) (sessionPeerReceipt initial k peer id) (sessionPeerReceiptDecoder initial k peer id)) :=
  Model.protocolExecutionProjection (Model.surfaceSlice k) (sessionPeerReceipt initial k peer id) (sessionPeerReceiptMixed initial k peer id) (sessionPeerReceiptDecoder initial k peer id)

theorem replyKeyRefinementInHost (initial : PeerApproval) :
    Model.HostSubstitution (replyKeyRefinement initial) :=
  Model.substituteInHost _

theorem sessionPeerReceiptInHost (initial : Model.SessionState) (k : Model.CardOccurrence) (peer : String)
    (id : Model.ApprovalId) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionPeerReceiptExecution initial k peer id)) :=
  Model.replayInHost _

end Unit24
