import Lean.Data.Json
open Lean
namespace Unit46

inductive Phase where | fresh | running | stopping | aborted | interrupted deriving DecidableEq
inductive Input where | deliver | stop | drain | crash | disconnect | reconnect
structure State where
  phase : Phase := .fresh
  admissions : Nat := 0
  deriving Inhabited, DecidableEq

def step (s : State) : Input → State
  | .deliver => if s.phase == .fresh then ⟨.running,1⟩ else s
  | .stop => if s.phase == .running then {s with phase := .stopping} else s
  | .drain => if s.phase == .stopping then {s with phase := .aborted} else s
  | .crash => if s.phase == .stopping || s.phase == .running then {s with phase := .interrupted} else s
  | .disconnect | .reconnect => s

theorem admission_bound (s : State) (h : s.admissions ≤ 1) (events : List Input) :
    (events.foldl step s).admissions ≤ 1 := by
  induction events generalizing s with
  | nil => exact h
  | cons e es ih =>
    apply ih
    cases e <;> cases s with | mk p n => cases p <;> simp_all [step]

theorem redelivery_noop (s : State) (h : s.phase ≠ .fresh) : step s .deliver = s := by
  cases s with | mk p n => cases p <;> simp_all [step]

theorem carrier_independent (s : State) : step (step s .disconnect) .reconnect = s := rfl

theorem cancelled_before_crash :
    ([.deliver,.stop,.drain,.crash,.deliver] : List Input).foldl step {} = ⟨.aborted,1⟩ := rfl
theorem crash_before_drain :
    ([.deliver,.stop,.crash,.drain,.deliver] : List Input).foldl step {} = ⟨.interrupted,1⟩ := rfl

structure Trace where
  admitted : Nat
  modelRequests : Nat
  effectIds : List String
  resultCode : String
  resultSource : Nat
  callSeq : Nat
  ending : String
  lastEnding : String
  oldId : String
  restoredId : String
  deriving FromJson

def judge (mode : String) (t : Trace) : Option String := Id.run do
  let drained := mode == "settled"
  if !(drained || mode == "pending") then return some "mode"
  let before := [.deliver,.disconnect,.deliver,.stop]
  let inputs := before ++ (if drained then [.drain,.crash] else [.crash]) ++ [.reconnect,.deliver,.crash,.deliver]
  let s := inputs.foldl step {}
  if t.admitted != s.admissions || t.oldId.isEmpty || t.oldId != t.restoredId then return some "admission"
  if t.modelRequests != 1 || t.effectIds != ["u39-old"] then return some "replay"
  let terminal := if s.phase == .aborted then "aborted" else "interrupted"
  if t.ending != terminal || t.lastEnding != terminal then return some "terminal"
  if t.resultCode != (if drained then "ABORTED" else "TOOL_OUTCOME_UNKNOWN") || t.resultSource != t.callSeq then return some "result"
  return none
end Unit46
