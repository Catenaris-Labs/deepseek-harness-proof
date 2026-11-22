import Lean.Data.Json
open Lean
namespace Unit51

def canStart (confined available : Bool) := !confined || available
theorem no_runner : canStart true false = false := rfl
theorem ready_runner : canStart true true = true := rfl

def belowLimits (count cap bytes next limit : Nat) := decide (count < cap ∧ bytes + next ≤ limit)
theorem admission_bounds (n cap bytes next limit : Nat) :
    belowLimits n cap bytes next limit = true ↔ n < cap ∧ bytes + next ≤ limit := by simp [belowLimits]
theorem full_refuses (cap used more maxBytes : Nat) : belowLimits cap cap used more maxBytes = false := by simp [belowLimits]

theorem one_byte_over_refuses (count cap used next limit : Nat) (h : used + next = limit + 1) :
    belowLimits count cap used next limit = false := by simp [belowLimits, h]

theorem release_recovers_capacity (used completed next limit cap : Nat)
    (fits : used + next ≤ limit) (slot : 0 < cap) :
    belowLimits 0 cap (used + completed - completed) next limit = true := by
  simp [belowLimits, slot, fits]

structure Trace where
  spawns : Nat
  calls : List String
  outcome : String
  wireBytes : Option (Nat × Nat) := none
  deriving FromJson

def judge (mode : String) (t : Trace) : Option String := Id.run do
  let byteCase := ["exact-bytes","over-bytes","released-bytes"].contains mode
  if !byteCase && !["unavailable","one","two"].contains mode then return some "mode"
  let starts := canStart true (mode != "unavailable")
  let mut second := belowLimits 1 (if mode == "one" then 1 else 2) 1 1 512
  if byteCase then
    let some (first, next) := t.wireBytes | return some "wire sizes"
    if first != 2044 || next != (if mode == "exact-bytes" then 2052 else 2053) then return some "wire sizes"
    let released := mode == "released-bytes"
    second := belowLimits (if released then 0 else 1) 4 (if released then 0 else first) next 4096
  if t.spawns != (if starts then 1 else 0) then return some "worker admission"
  if t.calls != (if !starts then [] else if second then ["first","second"] else ["first"]) then return some "binding admission"
  if t.outcome != (if !starts then "sandbox-unavailable" else if second then "success" else "protocol") then return some "settlement"
  return none
end Unit51
