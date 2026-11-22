import Lean.Data.Json
open Lean
namespace Unit43

inductive Body where | waiting | done deriving DecidableEq
inductive Result where | pending | aborted | success deriving DecidableEq

def result : Body → Bool → Result
  | .waiting, _ => .pending
  | .done, true => .aborted
  | .done, false => .success

theorem cancellation_waits : result .waiting true = .pending := rfl
theorem finished_after_cancel : result .done true = .aborted := rfl
theorem finished_normally : result .done false = .success := rfl
/-- The external writer's committed effects survive settlement by the harness. -/
def settle (effects : List α) (b : Body) (cancel : Bool) := (effects, result b cancel)
theorem committed_effects_survive (xs : List α) (b : Body) (c : Bool) : (settle xs b c).1 = xs := rfl

structure Trace where
  pendingEnds : Nat
  pendingResults : Nat
  external : List String
  code : String
  turnEnd : String
  requests : Nat
  deriving FromJson

def judge (mode : String) (t : Trace) : Option String := Id.run do
  if !["stop","finish"].contains mode then return some "mode"
  let stopped := mode == "stop"
  if t.pendingEnds != 0 || t.pendingResults != 0 then return some "closed before drain"
  let (effects,r) := settle ["before","after"] .done stopped
  if t.external != effects then return some "wrong effects"
  if t.code != (if r == .aborted then "ABORTED" else "success") then return some "wrong result"
  if t.turnEnd != (if stopped then "aborted" else "completed") then return some "wrong terminal"
  if t.requests != (if stopped then 1 else 2) then return some "model resumed"
  return none
end Unit43
