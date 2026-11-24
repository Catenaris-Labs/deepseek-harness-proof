import Model
import Lean.Data.Json
open Lean
namespace Unit48

attribute [local simp] Model.readSlot

def dispatch (records : List α) (slot : Nat) := Model.readSlot records slot
theorem recorded (p : α) : dispatch [p] 0 = some p := rfl
theorem missing (p : α) : dispatch [p] 1 = none := rfl
theorem acknowledged_only_with_receipt (accepted received : Bool) :
    (accepted && received) = true ↔ accepted = true ∧ received = true := by simp

inductive Handoff (α : Type) | missing | accepted (target : α) | received (target : α)
  deriving DecidableEq

def openSlot (files : List α) (index : Nat) : Handoff α :=
  (dispatch files index).elim .missing .accepted

def receive [DecidableEq α] (state : Handoff α) (target : α) : Handoff α :=
  if state = .accepted target then .received target else state

theorem wrong_receipt_preserves_pending [DecidableEq α] (sent other : α) (different : sent ≠ other) :
    receive (.accepted sent) other = .accepted sent := by simp [receive, different]

theorem missing_slot_cannot_produce_receipt [DecidableEq α] (xs : List α) (i : Nat)
    (absent : dispatch xs i = none) (target : α) : receive (openSlot xs i) target = .missing := by
  simp [openSlot, absent, receive, Option.elim]
structure OpenRequest where
  files : List (String × String)
  slots : List Nat
  deriving FromJson

/-- For the fixture's registered reader, project what was offered to it at
    each call. Actual receipt is independently observed in another process. -/
def offers (i : OpenRequest) := i.slots.map fun slot =>
  match openSlot i.files slot with
  | .accepted file => (204, some file)
  | _ => (404, none)

theorem offered_file_comes_from_its_slot (files : List (String × String)) (slot : Nat)
    (file : String × String) (found : dispatch files slot = some file) :
    offers ⟨files, [slot]⟩ = [(204, some file)] := by simp [offers, openSlot, found, Option.elim]

structure DesktopHandoffTrace where
  target : String
  received : String
  sentHash : String
  receivedHash : String
  opened : Nat
  missing : Nat
  handlerListed : Bool
  deriving FromJson

def judge (_ : String) (t : DesktopHandoffTrace) : Option String := Id.run do
  if !t.handlerListed || t.opened != 204 || t.missing != 404 then return some "admission"
  if t.target.isEmpty || receive (openSlot [t.target] 0) t.received != .received t.target then return some "receiver path"
  if t.sentHash.length != 64 || t.sentHash != t.receivedHash then return some "receiver bytes"
  return none

/-- The external observer watches a particular delivered path. Each opened
slot may issue a receipt for a different target. No Host acknowledgement is assumed. -/
def receiverChecks (i : OpenRequest) : List Bool := Id.run do
  let mut state := openSlot i.files 0
  let mut rows := #[]
  for slot in i.slots do
    if let some file := dispatch i.files slot then state := receive state file
    rows := rows.push (match state with | .received _ => true | _ => false)
  return rows.toList

def handoffReceiptRefinement [DecidableEq α] (files : List α) (index : Nat) : Smh.Refinement
    (⟨openSlot files index,receive⟩ : Smh.Machine (Handoff α) α)
    (Model.handoffReceipt (dispatch files index)) where
  state | .missing => (none,false) | .accepted x => (some x,false) | .received x => (some x,true)
  event := some
  init := by cases h : dispatch files index <;> simp [openSlot,h,Model.handoffReceipt,Option.elim]
  step s target := by
    cases s with
    | missing => simp [receive, Model.handoffReceipt]
    | accepted x | received x => by_cases same : x = target <;> simp [receive,Model.handoffReceipt,same]

theorem session_receipt_uses_offered_slot (s : Model.SessionState) (reader : Model.Reader)
    (slot limit : Nat) (version : Option String) (digest : List UInt8 → String) (d : Model.Download)
    (opened : Model.openDelivery s.services reader slot limit version digest = .content d) :
    dispatch s.services.manifest slot = some d.source :=
  (Model.opened_bytes_come_from_manifest _ _ _ _ _ _ _ opened).1

def sessionReceipt (k : Model.CardOccurrence) (files : List Model.FileRef) (index : Nat) :
    Smh.Refinement (Model.sessionProtocol (Model.sessionStep ({services := {manifest := files}} : Model.SessionState)
      (.service (.offer k index))) (fun actual => .service (.receipt k actual)))
      (Model.handoffReceipt (dispatch files index)) where
  state s := (s.services.offers k,s.services.received k)
  event := some
  init := by simp [Model.sessionProtocol,Model.sessionStep,Model.serviceStep,Model.putAt,Model.handoffReceipt,dispatch]
  step s actual := by simp [Model.sessionProtocol,Model.sessionStep,Model.serviceStep,Model.putAt,Model.handoffReceipt]

def receiptAddress (ref : Model.FileRef) : String × String :=
  (if ref.backend = .helper then "helper" else "local",ref.path)

theorem receipt_address_injective (a b : Model.FileRef) : receiptAddress a = receiptAddress b ↔ a = b := by
  obtain ⟨src,path⟩ := a; obtain ⟨dst,other⟩ := b
  cases src <;> cases dst <;> simp [receiptAddress]

def receiverAddress (k : Model.CardOccurrence) (offered : Model.FileRef) : Smh.Refinement Model.observedSession
    (Model.addressedReceipt ((receiptAddress offered).1,(receiptAddress offered).2,false)) :=
  Model.observeSession _ fun
    | .service (.receipt j actual) => if j = k then some (receiptAddress actual) else none
    | _ => none

theorem sessionReceiptMixed (k : Model.CardOccurrence) (files : List Model.FileRef) (index : Nat) :
    Model.servicesSlice.Tracks ((sessionReceipt k files index).state) :=
  Model.servicesSlice.tracks _ (fun _ => rfl)

private def sessionReceiptDecoder (k : Model.CardOccurrence) (files : List Model.FileRef) (index : Nat) : Model.DecoderFor (sessionReceipt k files index) where
  read
    | .service (.receipt j actual) => if j = k then some actual else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; simp

def sessionReceiptExecution (k : Model.CardOccurrence) (files : List Model.FileRef) (index : Nat) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution Model.servicesSlice (sessionReceipt k files index) (sessionReceiptDecoder k files index)) :=
  Model.protocolExecutionProjection Model.servicesSlice (sessionReceipt k files index) (sessionReceiptMixed k files index) (sessionReceiptDecoder k files index)

theorem handoffReceiptRefinementInHost [DecidableEq α] (files : List α) (index : Nat) :
    Model.HostSubstitution (handoffReceiptRefinement files index) :=
  Model.substituteInHost _

theorem sessionReceiptInHost (k : Model.CardOccurrence) (files : List Model.FileRef) (index : Nat) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionReceiptExecution k files index)) :=
  Model.replayInHost _

end Unit48
