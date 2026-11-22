import Lean.Data.Json
open Lean

namespace Unit52

structure Consent where
  parent : Bool
  child : Bool

def canWrite (c : Consent) := c.parent && c.child

theorem both_grants_required (c : Consent) :
    canWrite c = true ↔ c.parent = true ∧ c.child = true := by simp [canWrite]

theorem parent_grant_alone : canWrite ⟨true, false⟩ = false := rfl

theorem parent_refusal (child : Bool) : canWrite ⟨false, child⟩ = false := rfl

structure Trace where
  asked : List String
  decisions : List String
  presentBeforeAnswer : List Bool
  content : Option String
  deriving FromJson

def judge (mode : String) (t : Trace) : Option String := Id.run do
  if !["deny-root", "deny-child", "allow-child"].contains mode then return some "scenario"
  let c := Consent.mk (mode != "deny-root") (mode == "allow-child")
  let ids := if c.parent then ["u52-root", "u52-root:ptc:1"] else ["u52-root"]
  let decisions := if c.parent then ["allowed-once", if c.child then "allowed-once" else "rejected"] else ["rejected"]
  if t.asked != ids then return some "approval binding"
  if t.decisions != decisions then return some "decisions"
  if t.presentBeforeAnswer != List.replicate ids.length false then return some "before decision"
  if t.content != (if canWrite c then some "unit52 consent" else none) then return some "file effect"
  return none

end Unit52
