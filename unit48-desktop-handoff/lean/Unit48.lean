import Lean.Data.Json
open Lean
namespace Unit48

def dispatch (records : List α) (slot : Nat) := records[slot]?
theorem recorded (p : α) : dispatch [p] 0 = some p := rfl
theorem missing (p : α) : dispatch [p] 1 = none := rfl
theorem acknowledged_only_with_receipt (accepted received : Bool) :
    (accepted && received) = true ↔ accepted = true ∧ received = true := by simp

structure Trace where
  target : String
  received : String
  sentHash : String
  receivedHash : String
  opened : Nat
  missing : Nat
  handlerListed : Bool
  deriving FromJson

def judge (_ : String) (t : Trace) : Option String := Id.run do
  if !t.handlerListed || t.opened != 204 || t.missing != 404 then return some "admission"
  if t.target.isEmpty || dispatch [t.target] 0 != some t.received then return some "receiver path"
  if t.sentHash.length != 64 || t.sentHash != t.receivedHash then return some "receiver bytes"
  return none
end Unit48
