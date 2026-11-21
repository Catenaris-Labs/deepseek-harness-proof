import Lean.Data.Json

open Lean

namespace Unit12

inductive Tool | bash | write | read
  deriving DecidableEq

inductive Turn | active | disposed
  deriving DecidableEq

inductive Preset | auto | fullAccess
  deriving DecidableEq

inductive Result | ran | unknownTool | cancelled
  deriving DecidableEq

structure State where
  bashAvailable : Bool := true
  projectionsAvailable : Bool := true
  turn : Turn := .active
  preset : Preset := .auto

def removeTools (s : State) : State := { s with bashAvailable := false }

def withdrawProjections (s : State) : State :=
  { s with projectionsAvailable := false, turn := .disposed, preset := .fullAccess }

def mayStart (s : State) : Bool := decide (s.turn = .active)

def finishAllowedReview (s : State) (tool : Tool) : Result :=
  if !mayStart s then .cancelled
  else if tool = .bash && !s.bashAvailable then .unknownTool
  else .ran

theorem removal_keeps_review_environment (s : State) :
    (removeTools s).projectionsAvailable = s.projectionsAvailable ∧
    (removeTools s).preset = s.preset ∧ (removeTools s).turn = s.turn := by
  exact ⟨rfl, rfl, rfl⟩

theorem removed_bash_cannot_dispatch (s : State) (active : s.turn = .active) :
    finishAllowedReview (removeTools s) .bash = .unknownTool := by
  simp [finishAllowedReview, removeTools, mayStart, active]

theorem remaining_tool_can_dispatch (s : State) (tool : Tool)
    (active : s.turn = .active) (remaining : tool ≠ .bash) :
    finishAllowedReview (removeTools s) tool = .ran := by
  simp [finishAllowedReview, removeTools, mayStart, active, remaining]

theorem projection_withdrawal_closes_turn (s : State) :
    (withdrawProjections s).turn = .disposed ∧ mayStart (withdrawProjections s) = false := by
  exact ⟨rfl, rfl⟩

theorem late_review_cannot_dispatch_after_withdrawal (s : State) (tool : Tool) :
    finishAllowedReview (withdrawProjections s) tool = .cancelled := by
  simp [finishAllowedReview, withdrawProjections, mayStart]

structure Input where
  removeDuringReview : Bool
  stopProjections : Bool
  deriving FromJson

structure CallObservation where
  id : String
  executed : Bool
  isError : Bool
  errorCode : Option String
  inactiveProjection : Bool
  deriving DecidableEq, FromJson

structure Output where
  removals : List String
  oldGetterInactive : Bool
  hostInactiveProjection : Bool
  reviewAbort : Option String
  retainedPreset : Option String
  oldAutoAvailable : Option Bool
  presets : List String
  reviews : List Nat
  callCount : Nat
  turnEnd : String
  cancelCause : Option String
  results : List CallObservation
  deriving FromJson

def observe (index : Nat) (result : Result) : CallObservation :=
  let callId := s!"unit12-call-{index}"
  match result with
  | .ran => ⟨callId, true, false, none, false⟩
  | .unknownTool => ⟨callId, false, true, some "UNKNOWN_TOOL", false⟩
  | .cancelled => ⟨callId, false, true, some "ABORTED_BEFORE_DISPATCH", false⟩

def judge (i : Input) (out : Output) : Option String := do
  let initial : State := {}
  let removed := removeTools initial
  let after := if i.stopProjections then withdrawProjections removed else removed
  let first := finishAllowedReview (if i.removeDuringReview then removed else initial) .bash
  let completed :=
    [first, finishAllowedReview removed .write, finishAllowedReview after .write]
  let expected := if mayStart after then completed ++ [finishAllowedReview after .read] else completed
  if out.removals != ["bash", "glob", "grep"] then
    return "the production tool registry did not report the three removals"
  if out.oldGetterInactive != !after.projectionsAvailable || out.hostInactiveProjection then
    return "the stale getter and the live Host did not have the expected projection behavior"
  let stopped := after.turn = .disposed
  if out.reviewAbort != (if stopped then some "auto-review integration disposed" else none)
      || out.retainedPreset != (if stopped then some "danger-full-access" else none)
      || out.oldAutoAvailable != (if stopped then some false else none) then
    return "the pending review, retained permission read, or old Auto catalog did not settle as expected"
  if out.presets != (if stopped then ["workspace-write", "auto", "danger-full-access"] else ["workspace-write", "auto"]) then
    return "the permission history did not match the lifecycle"
  if out.turnEnd != (if stopped then "aborted" else "completed")
      || out.cancelCause != (if stopped then some "disposed" else none) then
    return "the effective turn state and the persisted turn ending disagree"
  if out.callCount != expected.length || out.reviews != List.range expected.length
      || out.results != expected.zipIdx.map (fun (result, index) => observe index result) then
    return "a tool was unexpectedly cancelled, wrongly dispatched, or produced a missing effect"
  none

end Unit12
