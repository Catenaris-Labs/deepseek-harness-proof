import Model
import Lean.Data.Json
open Lean
namespace Unit45

def deliver (limit size : Nat) (content : α) : Option α := if size ≤ limit then some content else none
theorem at_limit (limit : Nat) (content : α) : deliver limit limit content = some content := by simp [deliver]
theorem above_limit (limit size : Nat) (content : α) (h : limit < size) :
    deliver limit size content = none := by simp [deliver, Nat.not_le_of_gt h]
theorem accepted_content (limit size : Nat) (content observed : α)
    (h : deliver limit size content = some observed) : content = observed := by
  unfold deliver at h
  split at h <;> simp_all

/-- Both the decoder and the UI use the same measured byte count. -/
def downloadBytes (limit : Nat) (payload : List UInt8) := deliver limit payload.length payload

theorem extending_oversized_file_stays_refused (limit : Nat) (bytes extra : List UInt8)
    (large : limit < bytes.length) : downloadBytes limit (bytes ++ extra) = none := by
  apply above_limit
  simp only [List.length_append]
  omega

theorem successful_download_has_exact_bytes (limit : Nat) (src received : List UInt8) :
    downloadBytes limit src = some received ↔ src.length ≤ limit ∧ src = received := by
  by_cases fits : src.length ≤ limit <;> simp [downloadBytes, deliver, fits]
structure LargeDeliveryTrace where
  limit : Nat
  size : Nat
  original : String
  downloaded : Option String
  downloads : Nat
  refused : Bool
  card : Bool
  deriving FromJson

def judge (mode : String) (t : LargeDeliveryTrace) : Option String := Id.run do
  if !["exact","over"].contains mode || t.limit != 4*1024*1024 || t.original.length != 64 then return some "fixture"
  if t.size != t.limit + (if mode == "over" then 1 else 0) then return some "size"
  if t.downloaded != deliver t.limit t.size t.original then return some "content"
  if t.downloads != (if t.downloaded.isSome then 1 else 0) || t.refused != t.downloaded.isNone then return some "browser outcome"
  if !t.card then return some "delivery record"
  return none
structure DownloadSize where
  limit : Nat
  size : Nat
  digest : String
  deriving FromJson

def browserTransfer (i : DownloadSize) : List Json :=
  let bytes := deliver i.limit i.size i.digest
  let frame := fun (value : Option String) (failed : Bool) => Json.mkObj [
    ("downloads", toJson value.toList.length), ("digest", toJson value),
    ("failed", toJson failed), ("card", toJson true)]
  [frame none false, frame none false, frame none false, frame bytes bytes.isNone]

/-- Download eligibility includes the exact byte limit. -/
def sharedRefinement (limit : Nat) (bytes : List UInt8) : Smh.FnRefinement
    (fun size => Model.deliverWithin limit size bytes) (fun size => deliver limit size bytes) where
  input := id
  output := id
  agrees := by
    intro x
    simp [deliver, Model.deliverWithin, Model.acceptedValue]

/-- The size verdict is independent of the partition used to receive bytes. -/
def sizeRefinement : Smh.Refinement
    (⟨[],fun bytes chunk => bytes ++ chunk⟩ : Smh.Machine (List UInt8) (List UInt8)) Model.byteCursor where
  state := List.length
  event chunk := some chunk.length
  init := rfl
  step _ _ := List.length_append

theorem chunked_download_admission (chunks : List (List UInt8)) (limit : Nat) :
    (downloadBytes limit chunks.flatten).isSome =
      decide (Model.byteCursor.run (chunks.map List.length) ≤ limit) := by
  have h := sizeRefinement.run chunks
  have flatten (xs : List (List UInt8)) (prior : List UInt8) :
      xs.foldl List.append prior = prior ++ xs.flatten := by
    induction xs generalizing prior with
    | nil => simp
    | cons _ _ ih => simp [ih, List.append_assoc]
  simp [sizeRefinement] at h
  change (chunks.foldl List.append []).length = Model.byteCursor.run (chunks.map List.length) at h
  rw [flatten, List.nil_append] at h
  rw [← h]
  simp [downloadBytes,deliver]; split <;> simp_all

theorem session_open_obeys_limit (s : Model.SessionState) (reader : Model.Reader)
    (slot limit : Nat) (version : Option String) (digest : List UInt8 → String) (d : Model.Download)
    (opened : Model.openDelivery s.services reader slot limit version digest = .content d) :
    deliver limit d.bytes.length d.bytes = some d.bytes := by
  have fits := (Model.opened_bytes_come_from_manifest _ _ _ _ _ _ _ opened).2.2.1
  simp [deliver,fits]

def sessionTrace (k : Model.CardOccurrence) : Smh.Refinement Model.observedSession
    Model.byteCursor :=
  Model.observeUnit (sizeRefinement) (Model.onSurface k fun
    | .downloadChunk bytes => some bytes
    | _ => none)

def sessionResponseSize (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol {} (fun bytes => .signal k (.downloadChunk bytes)))
    Model.byteCursor where
  state s := (s.surfaces k).downloadSize
  event := fun bytes => some bytes.length
  init := rfl
  step s e := by
    simp [Model.sessionProtocol,Model.sessionStep,Model.surfaceStep,Model.putAt,Model.byteCursor]

theorem sessionResponseSizeMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks ((sessionResponseSize k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

def sessionResponseSizeExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine Model.byteCursor :=
  Model.responseBytesChannel.project k

theorem sizeRefinementInHost :
    Model.HostSubstitution (sizeRefinement) :=
  Model.substituteInHost _

theorem sessionResponseSizeInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionResponseSizeExecution k)) :=
  Model.replayInHost _

def nativeInput (k : Model.CardOccurrence) : Model.SessionOp → Option (List UInt8)
  | .signal j (.downloadChunk bs) => if k = j then some (bs) else none
  | _ => none

theorem sizeRefinementNative (k : Model.CardOccurrence) :
    Model.NativeAgreement (sizeRefinement) (sessionResponseSizeExecution k) (nativeInput k) := by
  apply Model.nativeAgreement
  intro e
  cases e <;> try rfl
  case signal j op =>
    by_cases same : k = j <;> cases op <;>
      simp [nativeInput,sizeRefinement,sessionResponseSizeExecution,Model.SurfaceChannel.project,
        Model.responseBytesChannel,same]
  case stop j => by_cases same : k = j <;> simp [nativeInput,sessionResponseSizeExecution,Model.SurfaceChannel.project,
      Model.responseBytesChannel,same]

end Unit45
