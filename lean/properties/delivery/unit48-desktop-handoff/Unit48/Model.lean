import Model
import Lean.Data.Json

/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Unit48

/-- Only this unit uses this protocol, so it is defined here rather than in the shared model. -/
def handoffReceipt [DecidableEq α] (offered : Option α) : Smh.Machine (Option α × Bool) α where
  init := (offered,false)
  step s target := (s.1,s.2 || decide (s.1 = some target))

attribute [local simp] Model.readSlot

def dispatch (records : List α) (slot : Nat) := Model.readSlot records slot

inductive Handoff (α : Type) | missing | accepted (target : α) | received (target : α)
  deriving DecidableEq

def openSlot (files : List α) (index : Nat) : Handoff α :=
  (dispatch files index).elim .missing .accepted

def receive [DecidableEq α] (state : Handoff α) (target : α) : Handoff α :=
  if state = .accepted target then .received target else state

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

def receiptAddress (ref : Model.FileRef) : String × String :=
  (if ref.backend = .helper then "helper" else "local",ref.path)

end Unit48
