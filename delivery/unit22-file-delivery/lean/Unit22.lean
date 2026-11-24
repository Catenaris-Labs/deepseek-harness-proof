import Model
import Lean.Data.Json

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

theorem success_records_the_original_owner_and_call (owner : Owner) (callId : Model.ToolCallId) (files : List File) :
    declare owner callId (.success files) = [{ owner, callId, files }] := by rfl

theorem failed_call_creates_no_declaration (owner : Owner) (callId : Model.ToolCallId) :
    declare owner callId .failure = [] := by rfl

theorem unavailable_tool_creates_no_declaration (owner : Owner) (callId : Model.ToolCallId) :
    declare owner callId .unavailable = [] := by rfl

theorem card_reads_only_its_turn (owner : Owner) (callId : Model.ToolCallId) (files : List File) :
    cards owner (declare owner callId (.success files)) = files := by
  simp [cards, declare]

theorem distinct_owners_never_share_cards (declared viewed : Owner) (ne : declared ≠ viewed)
    (callId : Model.ToolCallId) (files : List File) :
    cards viewed (declare declared callId (.success files)) = [] := by
  simp [cards, declare, ne]

theorem accessible_source_returns_current_bytes (bytes : String) : readCurrent (some bytes) = .ok bytes := by rfl

theorem missing_source_returns_explicit_error : readCurrent none = .error "missing" := by rfl

theorem same_name_in_another_session_uses_its_own_source
    (a b : Model.SessionId) (path aBytes bBytes : String) (different : b ≠ a) :
    workspaceSource b path [((a, path), aBytes), ((b, path), bBytes)] = some bBytes := by
  simp [workspaceSource, Ne.symm different]

theorem cold_restart_retains_declared_cards (host : Host) (owner : Owner) :
    cards owner (restart host).durable = cards owner host.durable := by rfl

theorem cold_restart_preserves_change_announcements (host : Host) :
    (restart host).changeAnnouncements = host.changeAnnouncements := by rfl

theorem cold_restart_drops_live_change_summaries (host : Host) : (restart host).liveChanges = [] := by rfl

theorem repeating_restart_is_idempotent (host : Host) : restart (restart host) = restart host := by rfl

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

/-- Delivery reads the current contents of the resolved source. -/
def sharedRefinement : Smh.FnRefinement
    (fun bytes : Option String => Model.deliverFrom false true bytes none) (readCurrent) where
  input := id
  output := fun bytes => bytes.elim (.error "missing") Except.ok
  agrees := by
    intro x
    cases x <;> rfl

inductive FileJournalOp | present (o : Owner) (id : Model.ToolCallId) (r : PresentResult) | restart

def fileJournalStep (h : Host) : FileJournalOp → Host
  | .present o id r => {h with durable := h.durable ++ declare o id r}
  | .restart => restart h

def deliveryRefinement (watched : Owner) : Smh.Refinement
    (⟨⟨[],[],[]⟩,fileJournalStep⟩ : Smh.Machine Host FileJournalOp)
    (Model.historyFeed (α := List File) []) where
  state h := (h.durable.filter (fun d => decide (d.owner = watched))).map Declaration.files
  event
    | .present owner _ (.success files) => if owner = watched then some files else none
    | _ => none
  init := rfl
  step h e := by
    cases e with
    | restart => rfl
    | present o id r =>
      cases r <;> by_cases same : o = watched <;>
        simp [fileJournalStep, declare, List.filter_append, Model.historyFeed, same]

theorem session_cold_manifest (s : Model.SessionState) (ref : Model.FileRef) :
    (Model.sessionMachine.runFrom s [.service (.publish ref),.restart]).services.manifest =
      s.services.manifest ++ [ref] := rfl

def manifestProjection : Smh.Refinement
    (Model.sessionProtocol {} (fun ref => .service (.publish ref)))
    (Model.historyFeed (α := Model.FileRef) []) where
  state s := s.services.manifest
  event := some
  init := rfl
  step _ _ := rfl

def backingService (file : Model.FileRef) : Smh.Refinement Model.observedSession
    (Model.selectedSource (decide (file.backend = .helper),false,(none : Option (List UInt8)))) :=
  Model.observeSession _ fun
    | .service (.store source bytes) =>
      if source.path = file.path then some (.replace (source.backend == .helper) bytes) else none
    | .service (.link online) => some (.link online)
    | _ => none

def offeredFileReceipt (k : Model.CardOccurrence) (files : List Model.FileRef) (slot : Nat) : Smh.Refinement Model.observedSession
    (Model.handoffReceipt files[slot]?) :=
  Model.observeSession _ fun
    | .service (.receipt j actual) => if j = k then some actual else none
    | _ => none

theorem manifestProjectionMixed  :
    Model.servicesSlice.Tracks ((manifestProjection).state) :=
  Model.servicesSlice.tracks _ (fun _ => rfl)

private def manifestProjectionDecoder  : Model.DecoderFor (manifestProjection) where
  read
    | .service (.publish ref) => some ref
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; simp

def manifestProjectionExecution  : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution Model.servicesSlice (manifestProjection) (manifestProjectionDecoder)) :=
  Model.protocolExecutionProjection Model.servicesSlice (manifestProjection) (manifestProjectionMixed) (manifestProjectionDecoder)

theorem deliveryRefinementInHost (watched : Owner) :
    Model.HostSubstitution (deliveryRefinement watched) :=
  Model.substituteInHost _

theorem manifestProjectionInHost  (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (manifestProjectionExecution)) :=
  Model.replayInHost _

end Unit22
