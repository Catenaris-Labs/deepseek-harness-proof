import Model
import Lean.Data.Json

/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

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

inductive Source | local | remote deriving DecidableEq

structure ReadPlan (α : Type) where
  backend : Source
  content : Option α
  deriving DecidableEq

def readDelivery (source : Source) (localFile remoteFile : Option α) : ReadPlan α :=
  match source with
  | .local => ⟨.local, localFile⟩
  | .remote => ⟨.remote, remoteFile⟩

/-- Stat is completed against the registered service. A later disconnect
    can change the byte read without changing the selected backing source. -/
structure HelperTransfer (α : Type) where
  source : Source
  localFile : Option α
  remoteFile : Option α
  connected : Bool

def finishRead (t : HelperTransfer α) :=
  readDelivery t.source t.localFile (if t.connected then t.remoteFile else none)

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

inductive TransferChange (α : Type) | localFile (bytes : Option α) | remoteFile (bytes : Option α)
  | link (online : Bool)

def applyTransfer (s : HelperTransfer α) : TransferChange α → HelperTransfer α
  | .localFile bytes => {s with localFile := bytes}
  | .remoteFile bytes => {s with remoteFile := bytes}
  | .link online => {s with connected := online}

def routeView (s : HelperTransfer α) := match s.source with
  | .local => (false,true,s.localFile)
  | .remote => (true,s.connected,s.remoteFile)

end Unit47
