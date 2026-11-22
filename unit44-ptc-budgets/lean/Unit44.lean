import Lean.Data.Json
open Lean
namespace Unit44

/-- Length of a retained prefix of ASCII text, given an available payload budget. -/
def retained (n limit : Nat) := min n limit
theorem bounded (n limit : Nat) : retained n limit ≤ limit := Nat.min_le_right ..
theorem short_preserved (n limit : Nat) (h : n ≤ limit) : retained n limit = n := Nat.min_eq_left h
theorem overflows (n limit : Nat) (h : limit < n) : retained n limit < n := Nat.lt_of_le_of_lt (bounded n limit) h

structure Trace where
  text : String
  truncated : Bool
  calls : List String
  error : String
  fresh : String
  deriving FromJson

def judge (mode : String) (t : Trace) : Option String := Id.run do
  if !["fits","overflow","deadline","tight-deadline"].contains mode then return some "mode"
  let timedOut := mode == "deadline" || mode == "tight-deadline"
  if t.truncated != (mode == "overflow" || mode == "tight-deadline") then return some "truncation"
  let prefixText := if mode == "deadline" then "began\n" else if mode == "tight-deadline" then "" else if mode == "fits" then "hello\n" else String.ofList (List.replicate (retained 129 60) 'x')
  if t.text != prefixText then return some "output"
  if t.calls != (if timedOut then ["before"] else ["before","after"]) then return some "execution"
  if t.error != (if timedOut then "timeout" else "success") then return some "settlement"
  if t.fresh != "fresh\n" then return some "subsequent run"
  return none
end Unit44
