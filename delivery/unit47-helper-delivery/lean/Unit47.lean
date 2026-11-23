import Model
import Lean.Data.Json
open Lean
namespace Unit47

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

end Unit47
