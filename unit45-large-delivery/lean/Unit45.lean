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

structure Trace where
  limit : Nat
  size : Nat
  original : String
  downloaded : Option String
  downloads : Nat
  refused : Bool
  card : Bool
  deriving FromJson

def judge (mode : String) (t : Trace) : Option String := Id.run do
  if !["exact","over"].contains mode || t.limit != 4*1024*1024 || t.original.length != 64 then return some "fixture"
  if t.size != t.limit + (if mode == "over" then 1 else 0) then return some "size"
  if t.downloaded != deliver t.limit t.size t.original then return some "content"
  if t.downloads != (if t.downloaded.isSome then 1 else 0) || t.refused != t.downloaded.isNone then return some "browser outcome"
  if !t.card then return some "delivery record"
  return none
end Unit45
