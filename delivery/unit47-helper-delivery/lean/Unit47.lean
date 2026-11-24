import Model
import Lean.Data.Json
open Lean
namespace Unit47

/-- Only this unit uses this protocol, so it is defined here rather than in the shared model. -/
inductive SourceChange (α : Type) | replace (remote : Bool) (bytes : Option α) | link (online : Bool)
def selectedSource (initial : Bool × Bool × Option α) :
    Smh.Machine (Bool × Bool × Option α) (SourceChange α) where
  init := initial
  step s e := match e with
    | .replace remote b => if remote == s.1 then (s.1,s.2.1,b) else s
    | .link online => if s.1 then (true,online,s.2.2) else s


/-- Downloading a remote delivery observes the backing service's reply. -/
def download (reply : Option α) (_hostCopy : α) := reply

theorem exact (b host : α) : download (some b) host = some b := rfl
theorem lost_helper (host : α) : download none host = none := rfl
theorem independent (r : Option α) (a b : α) : download r a = download r b := rfl

inductive Source | local | remote deriving DecidableEq
structure ReadPlan (α : Type) where
  backend : Source
  content : Option α
  deriving DecidableEq

def readDelivery (source : Source) (localFile remoteFile : Option α) : ReadPlan α :=
  match source with
  | .local => ⟨.local, localFile⟩
  | .remote => ⟨.remote, remoteFile⟩

theorem remote_failure_cannot_substitute_local_file (a b : Option α) :
    readDelivery .remote a (none : Option α) = readDelivery .remote b none ∧
    (readDelivery .remote a (none : Option α)).content = none := ⟨rfl,rfl⟩
/-- Stat is completed against the registered service. A later disconnect
    can change the byte read without changing the selected backing source. -/
structure HelperTransfer (α : Type) where
  source : Source
  localFile : Option α
  remoteFile : Option α
  connected : Bool

def finishRead (t : HelperTransfer α) :=
  readDelivery t.source t.localFile (if t.connected then t.remoteFile else none)

theorem disconnect_after_stat (localFile remoteFile : Option α) :
    (finishRead ⟨.remote,localFile,remoteFile,false⟩).content = none ∧
    (finishRead ⟨.remote,localFile,remoteFile,true⟩).content = remoteFile := ⟨rfl,rfl⟩

structure DownloadInput where
  sourceHash : String
  localHash : String
  online : Bool
  deriving FromJson

def expectedArtifact (input : DownloadInput) :=
  (finishRead ⟨.remote, some input.localHash, some input.sourceHash, input.online⟩).content

structure HelperDeliveryTrace where
  source : String
  hostCopy : String
  reply : Option String
  received : Option String
  reads : Nat
  feedback : Bool
  deriving FromJson

def judge (mode : String) (t : HelperDeliveryTrace) : Option String := Id.run do
  if !["online","offline"].contains mode || t.source == t.hostCopy || t.source.length != 64 || t.hostCopy.length != 64 then return some "source fixture"
  let expected := (finishRead ⟨.remote, some t.hostCopy, some t.source, mode == "online"⟩).content
  if t.reply != expected || t.reads != 1 then return some "helper observation"
  if t.received != expected then return some "download"
  if t.feedback != t.received.isNone then return some "browser feedback"
  return none
def browserTransfer (i : DownloadInput) : List Json :=
  let bytes := expectedArtifact i
  let frame := fun (value : Option String) (failed : Bool) => Json.mkObj [
    ("downloads", toJson value.toList.length), ("digest", toJson value),
    ("failed", toJson failed), ("card", toJson true)]
  [frame none false, frame none false, frame none false, frame bytes bytes.isNone]

/-- A remote read uses the remote source and requires a live connection. -/
def sharedRefinement : Smh.FnRefinement
    (fun p : Bool × Bool × Option String × Option String => Model.deliverFrom p.1 p.2.1 p.2.2.1 p.2.2.2) (fun t : HelperTransfer String => (finishRead t).content) where
  input := fun t => (decide (t.source = .remote), t.connected, t.localFile, t.remoteFile)
  output := id
  agrees := by
    intro x
    cases x with | mk source localFile remoteFile connected => cases source <;> rfl

inductive TransferChange (α : Type) | localFile (bytes : Option α) | remoteFile (bytes : Option α)
  | link (online : Bool)

def applyTransfer (s : HelperTransfer α) : TransferChange α → HelperTransfer α
  | .localFile bytes => {s with localFile := bytes}
  | .remoteFile bytes => {s with remoteFile := bytes}
  | .link online => {s with connected := online}

def routeView (s : HelperTransfer α) := match s.source with
  | .local => (false,true,s.localFile)
  | .remote => (true,s.connected,s.remoteFile)

def sourceRefinement (initial : HelperTransfer α) : Smh.Refinement
    (⟨initial,applyTransfer⟩ : Smh.Machine (HelperTransfer α) _)
    (selectedSource (routeView initial)) where
  state := routeView
  event | .localFile b => some (.replace false b) | .remoteFile b => some (.replace true b)
        | .link online => some (.link online)
  init := rfl
  step s e := by cases s with | mk src l r on => cases src <;> cases e <;> rfl

theorem selected_bytes_match_read (s : HelperTransfer α) :
    (finishRead s).content = if (routeView s).2.1 then (routeView s).2.2 else none := by
  cases s with | mk source l r on => cases source <;> cases on <;> rfl

theorem session_source_matches_helper (s : Model.SessionState) (path : String) (src : Source) :
    let disk :=  s.services.files ⟨.localDisk,path⟩
    let remote := s.services.files ⟨.helper,path⟩
    (finishRead ⟨src,disk,remote,s.services.helperOnline⟩).content =
      Model.sourceBytes s.services ⟨(match src with | .local => .localDisk | .remote => .helper),path⟩ := by
  cases src <;> cases h : s.services.helperOnline <;> simp [finishRead,readDelivery,Model.sourceBytes,h]

def sessionHelper (path : String) (src : Source) : Smh.Refinement
    (Model.sessionProtocol {} (fun e : SourceChange (List UInt8) =>
      match e with
      | .replace remote bs => .service (.store ⟨if remote then .helper else .localDisk,path⟩ bs)
      | .link on => .service (.link on)))
    (selectedSource (decide (src = .remote),false,(none : Option (List UInt8)))) where
  state s := (decide (src = .remote),decide (src = .remote) && s.services.helperOnline,
    s.services.files ⟨if src = .remote then .helper else .localDisk,path⟩)
  event := some
  init := by cases src <;> rfl
  step s e := by
    cases e with
    | replace remote bs => cases src <;> cases remote <;>
        simp [Model.sessionProtocol,Model.sessionStep,Model.serviceStep,selectedSource,Model.putAt]
    | link on => cases src <;> rfl

theorem sessionHelperMixed (path : String) (src : Source) :
    Model.servicesSlice.Tracks ((sessionHelper path src).state) :=
  Model.servicesSlice.tracks _ (fun _ => rfl)

private def sessionHelperDecoder (path : String) (src : Source) : Model.DecoderFor (sessionHelper path src) where
  read
    | .service (.store ⟨.localDisk,file⟩ bs) => if file = path then some (.replace false bs) else none
    | .service (.store ⟨.helper,file⟩ bs) => if file = path then some (.replace true bs) else none
    | .service (.link on) => some (.link on)
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; cases x <;> simp <;> grind

def sessionHelperExecution (path : String) (src : Source) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution Model.servicesSlice (sessionHelper path src) (sessionHelperDecoder path src)) :=
  Model.protocolExecutionProjection Model.servicesSlice (sessionHelper path src) (sessionHelperMixed path src) (sessionHelperDecoder path src)

theorem sourceRefinementInHost (initial : HelperTransfer α) :
    Model.HostSubstitution (sourceRefinement initial) :=
  Model.substituteInHost _

theorem sessionHelperInHost (path : String) (src : Source) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionHelperExecution path src)) :=
  Model.replayInHost _

end Unit47
