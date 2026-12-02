import Model
import Lean.Data.Json


/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Unit24

/-- Only this unit uses this protocol, so it is defined here rather than in the shared model. -/
def addressedReceipt (initial : String × String × Bool) :
    Smh.Machine (String × String × Bool) (String × String) where
  init := initial
  step s e := (s.1,s.2.1,s.2.2 || decide ((s.1,s.2.1) = e))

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

def ownerReply (pending : PeerApproval) : Reply := ⟨.owner, true, pending.peer, pending.event⟩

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

structure RouteFrame where
  timeline : Bool
  fileBodies : List (Option String)
  status : List Nat
  handlerVisits : Nat
  deriving DecidableEq

/-- One request op on the route, given whether the session is shared and the handler
visits so far. -/
def routeFrame (contentVersions shared : Bool) (entered : Nat) (op : RequestOp) : RouteFrame :=
  let owner := match op with | .inspectOwner => true | _ => false
  let actor := if owner then Model.SessionPrincipal.owner else .viewer "reader"
  let file : FileDelivery := ⟨"sample",shared⟩
  let allowFile := fileResponse .media actor file == .contents "sample"
  let status := if allowFile then (if contentVersions then 200 else 302) else 403
  let requested := match op with | .inspectOwner | .inspectViewer => true | _ => false
  let bodies : List (Option String) := if !requested || !contentVersions then
      (if requested then [none,none] else []) else
    match fileResponse .media actor file with
    | .contents bytes => [some bytes,some ""]
    | _ => [none,none]
  ⟨mayReadTimeline actor file, bodies, if requested then [status,status] else [],
    if requested && allowFile then entered + 2 else entered⟩

def routeFramesFrom (contentVersions shared : Bool) (entered : Nat) : List RequestOp → List RouteFrame
  | [] => []
  | op :: rest =>
    let shared := match op with | .share => true | .unshare => false | _ => shared
    let frame := routeFrame contentVersions shared entered op
    frame :: routeFramesFrom contentVersions shared frame.handlerVisits rest

def routeFramesFor (contentVersions : Bool) (ops : List RequestOp) : List RouteFrame :=
  routeFramesFrom contentVersions false 0 ops

def RouteFrame.json (f : RouteFrame) : Json :=
  Json.mkObj [("timeline",toJson f.timeline),("fileBodies",toJson f.fileBodies),
    ("status",toJson f.status),("handlerVisits",toJson f.handlerVisits)]

/-- Once a principal has been identified, the timeline, decision RPC and
exact file route have independently observable admission decisions. The link names the
file's content digest. The fork `254a15c` versions files by content, so an admitted request
is served; the original `2e39e70` versions them by metadata (`contentVersions := false`,
issue 7), so an admitted request is redirected (302) to the metadata version. -/
def routeStepsFor (contentVersions : Bool) (ops : List RequestOp) : List Json :=
  (routeFramesFor contentVersions ops).map RouteFrame.json

def routeSteps := routeStepsFor false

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

end Unit24
