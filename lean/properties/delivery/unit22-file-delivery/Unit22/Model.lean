import Model
import Lean.Data.Json


/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Unit22

structure Owner where
  session : Model.SessionId
  turn : Model.TurnNumber
  deriving DecidableEq, FromJson

structure File where
  path : String
  description : String
  deriving DecidableEq, FromJson, ToJson

structure Declaration where
  owner : Owner
  callId : Model.ToolCallId
  files : List File
  deriving DecidableEq, FromJson

inductive PresentResult | success (files : List File) | failure | unavailable

def declare (owner : Owner) (callId : Model.ToolCallId) : PresentResult → List Declaration
  | .success files => [{ owner, callId, files }]
  | .failure | .unavailable => []

def cards (owner : Owner) (log : List Declaration) : List File :=
  (log.filter (fun event => decide (event.owner = owner))).flatMap Declaration.files

def readCurrent (source : Option String) : Except String String :=
  match source with
  | none => .error "missing"
  | some bytes => .ok bytes

def workspaceSource (session : Model.SessionId) (path : String) (sources : List ((Model.SessionId × String) × String)) : Option String :=
  (sources.find? fun entry => entry.1 == (session, path)).map Prod.snd

structure Host where
  durable : List Declaration
  changeAnnouncements : List Owner
  liveChanges : List (Owner × List String)
  deriving DecidableEq

def restart (host : Host) : Host := { host with liveChanges := [] }

structure DeliveryObservation where
  declarations : List Declaration
  coldDeclarations : List Declaration
  firstCards : List File
  secondCards : List File
  otherCards : List File
  failedCards : List File
  coldFirstCards : List File
  coldSecondCards : List File
  coldOtherCards : List File
  opened : String
  downloaded : String
  otherDownloaded : String
  coldDownloaded : String
  missingOpenStatus : Nat
  missingOpenReported : Bool
  missingDownloadDisabled : Bool
  coldMissingReported : Bool
  missingToolError : String
  liveChanges : List String
  coldSummaryStatus : Nat
  coldChangeCardCount : Nat
  announcementPreserved : Bool
  coldModelRequests : Nat
  deriving FromJson

structure DisabledObservation where
  advertised : Bool
  toolError : String
  failureShown : Bool
  declarations : List Declaration
  cards : List File
  deriving FromJson

inductive DeliveryInput | delivery | disabled
  deriving FromJson

def judgeDelivery (out : DeliveryObservation) : Option String := do
  let a1 : Owner := ⟨⟨"A"⟩, 1⟩
  let a2 : Owner := ⟨⟨"A"⟩, 2⟩
  let a3 : Owner := ⟨⟨"A"⟩, 3⟩
  let b1 : Owner := ⟨⟨"B"⟩, 1⟩
  let aFile : File := ⟨"report.txt", "A first delivery"⟩
  let aNext : File := ⟨"second.txt", "A second delivery"⟩
  let bFile : File := ⟨"report.txt", "B first delivery"⟩
  let saved := declare a1 ⟨"u22-present-A1"⟩ (.success [aFile])
    ++ declare a2 ⟨"u22-present-A2"⟩ (.success [aNext])
    ++ declare a3 ⟨"u22-present-A3"⟩ .failure
    ++ declare b1 ⟨"u22-present-B1"⟩ (.success [bFile])
  let host : Host := { durable := saved, changeAnnouncements := [a1], liveChanges := [(a1, [aFile.path])] }
  if out.declarations != host.durable || out.coldDeclarations != (restart host).durable
      || out.firstCards != cards a1 saved || out.secondCards != cards a2 saved
      || out.otherCards != cards b1 saved || out.failedCards != cards a3 saved then
    return "declarations or original cards differ by session, turn, or call"
  let sources := [((a1.session, aFile.path), "A current bytes\n"), ((b1.session, bFile.path), "B original bytes\n")]
  let aBytes := (readCurrent (workspaceSource a1.session aFile.path sources)).toOption
  let bBytes := (readCurrent (workspaceSource b1.session bFile.path sources)).toOption
  if some out.opened != aBytes || some out.downloaded != aBytes
      || some out.otherDownloaded != bBytes || some out.coldDownloaded != aBytes then
    return "opening or downloading did not use current bytes in the owning workspace"
  if out.missingOpenStatus != 404 || !out.missingOpenReported || !out.missingDownloadDisabled
      || !out.coldMissingReported || out.missingToolError != "FS_NOT_FOUND" then
    return "missing source did not produce an explicit unavailable result"
  if out.coldFirstCards != cards a1 (restart host).durable
      || out.coldSecondCards != cards a2 (restart host).durable
      || out.coldOtherCards != cards b1 (restart host).durable || out.coldModelRequests != 0 then
    return "restart failed to project the durable declarations without replay"
  if out.liveChanges != [aFile.path] || !out.announcementPreserved
      || out.coldSummaryStatus != 404 || out.coldChangeCardCount != 0 then
    return "the change announcement and its live-only summary did not follow their lifetimes"
  none

def judgeDisabled (out : DisabledObservation) : Option String :=
  if !out.advertised && out.toolError = "UNKNOWN_TOOL" && out.failureShown
      && out.declarations = declare ⟨⟨"A"⟩, 1⟩ ⟨"u22-present-OFF"⟩ .unavailable && out.cards = [] then none
  else some "an unavailable presentation tool must report failure without declaring a file"

def judge (input : DeliveryInput) (output : Json) : Option String :=
  match input with
  | .delivery =>
    match fromJson? output with
    | .ok (out : DeliveryObservation) => judgeDelivery out
    | .error reason => some reason
  | .disabled =>
    match fromJson? output with
    | .ok (out : DisabledObservation) => judgeDisabled out
    | .error reason => some reason

structure WorkspaceRead where
  owner : Model.SessionId
  path : String
  sources : List ((Model.SessionId × String) × String)
  deriving FromJson

def predictRead (i : WorkspaceRead) :=
  (readCurrent (workspaceSource i.owner i.path i.sources)).toOption

structure PresentOp where
  owner : Owner
  callId : Model.ToolCallId
  file : File
  available : Bool
  deriving FromJson

def deliveryCards (ops : List PresentOp) : List (List File) :=
  let log := ops.flatMap fun op =>
    declare op.owner op.callId (if op.available then .success [op.file] else .failure)
  ops.map fun op => cards op.owner (restart ⟨log,[],[]⟩).durable

def changeStages (path : String) : List Json :=
  let owner : Owner := ⟨⟨"A"⟩,1⟩
  let warm : Host := ⟨[],[owner],[(owner,[path])]⟩
  [warm,restart warm,restart (restart warm)].map fun h =>
    let details := h.liveChanges.lookup owner
    Json.mkObj [("announced",toJson (h.changeAnnouncements.contains owner)),
      ("status",toJson (if details.isSome then 200 else 404)),
      ("cards",toJson (if details.isSome then 1 else 0))]

def presentOutcome (installed sourcePresent : Bool) (file : File) : PresentResult :=
  if !installed then .unavailable else if sourcePresent then .success [file] else .failure

structure PresentInput where
  installed : Bool
  sourcePresent : Bool
  file : File
  deriving FromJson

def presentPrediction (input : PresentInput) : Json :=
  let ⟨installed, sourcePresent, file⟩ := input
  let owner := Owner.mk ⟨"A"⟩ 1
  let result := presentOutcome installed sourcePresent file
  let ds := declare owner ⟨"u22-present-OFF"⟩ result
  let err : Option String := match result with
    | .success _ => none | .failure => some "FS_NOT_FOUND" | .unavailable => some "UNKNOWN_TOOL"
  Json.mkObj [("advertised", toJson installed), ("error", toJson err),
    ("declarations", toJson ds.length), ("cards", toJson (cards owner ds))]

inductive FileJournalOp | present (o : Owner) (id : Model.ToolCallId) (r : PresentResult) | restart

def fileJournalStep (h : Host) : FileJournalOp → Host
  | .present o id r => {h with durable := h.durable ++ declare o id r}
  | .restart => restart h

end Unit22
