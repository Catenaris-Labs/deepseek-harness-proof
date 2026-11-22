import Lean.Data.Json
open Lean
namespace Unit47

/-- Downloading a remote delivery observes the backing service's reply. -/
def download (reply : Option α) (_hostCopy : α) := reply

theorem exact (b host : α) : download (some b) host = some b := rfl
theorem lost_helper (host : α) : download none host = none := rfl
theorem independent (r : Option α) (a b : α) : download r a = download r b := rfl

structure Trace where
  source : String
  hostCopy : String
  reply : Option String
  received : Option String
  reads : Nat
  feedback : Bool
  deriving FromJson

def judge (mode : String) (t : Trace) : Option String := Id.run do
  if !["online","offline"].contains mode || t.source == t.hostCopy || t.source.length != 64 || t.hostCopy.length != 64 then return some "source fixture"
  if t.reply != (if mode == "online" then some t.source else none) || t.reads != 1 then return some "helper observation"
  if t.received != download t.reply t.hostCopy then return some "download"
  if t.feedback != t.received.isNone then return some "browser feedback"
  return none
end Unit47
