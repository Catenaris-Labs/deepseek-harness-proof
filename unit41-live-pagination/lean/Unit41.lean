import Lean.Data.Json
open Lean
namespace Unit41

def prepend (history current : List α) := history ++ current
def appendLive (current live : List α) := current ++ live

theorem page_live_commute (older tail live : List α) :
    appendLive (prepend older tail) live = prepend older (appendLive tail live) := by
  simp [appendLive,prepend,List.append_assoc]
theorem page_live_length (older tail live : List α) :
    (appendLive (prepend older tail) live).length = older.length + tail.length + live.length := by
  simp [prepend,appendLive,Nat.add_assoc]

structure Trace where
  older : List String
  tail : List String
  live : List String
  screen : List String
  disk : List String
  deriving FromJson

def judge (mode : String) (t : Trace) : Option String := Id.run do
  if !["page-first","live-first"].contains mode then return some "mode"
  if t.older.isEmpty || t.tail.isEmpty || t.live.isEmpty then return some "missing interval"
  let expected := if mode == "live-first" then prepend t.older (appendLive t.tail t.live)
                  else appendLive (prepend t.older t.tail) t.live
  if t.disk != expected then return some "journal"
  if t.screen != expected then return some "display"
  return none
end Unit41
