import Lean.Data.Json
open Lean
namespace Unit42

inductive Phase where | active | stopped | failed (code : String) | completed
  deriving DecidableEq

def settle (p ending : Phase) := if p = .active then ending else p
def manual : Phase → Bool
  | .failed code => ["RATE_LIMIT","SERVER","TIMEOUT","TRANSPORT","EMPTY_RESPONSE","STREAM_CLOSED"].contains code
  | _ => false

theorem stop_first (code : String) : settle (settle .active .stopped) (.failed code) = .stopped := rfl
theorem failure_first (code : String) : settle (settle .active (.failed code)) .stopped = .failed code := rfl
theorem stopped_not_eligible : manual .stopped = false := rfl
theorem completed_not_eligible : manual .completed = false := rfl
theorem timeout_eligible : manual (.failed "TIMEOUT") = true := by decide

structure Trace where
  endings : List String
  users : List String
  requests : Nat
  retryAdmitted : Bool
  finalRefused : Bool
  deriving FromJson

def judge (mode : String) (t : Trace) : Option String := Id.run do
  let stopped := mode == "stop-first"
  if !["stop-first","server-first","timeout"].contains mode then return some "mode"
  let code := if mode == "timeout" then "TIMEOUT" else "SERVER"
  let phase := if stopped then settle (settle .active .stopped) (.failed code) else settle (settle .active (.failed code)) .stopped
  if t.retryAdmitted != manual phase || !t.finalRefused then return some "admission"
  if t.endings != (if stopped then ["aborted"] else [code,"completed"]) then return some "terminal"
  if t.requests != (if stopped then 1 else 2) then return some "request count"
  if t.users != (if stopped then ["user"] else ["user","retry"]) then return some "duplicate input"
  return none
end Unit42
