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

inductive Change | removeRegistration | withdrawService

def change (s : State) : Change → State
  | .removeRegistration => removeTools s
  | .withdrawService => withdrawProjections s

theorem registrations_alone_preserve_turn (s : State) (n : Nat) :
    ((List.replicate n Change.removeRegistration).foldl change s).turn = s.turn := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, change, removeTools] using ih (removeTools s)

theorem disposed_turn_stays_closed (s : State) (events : List Change) (closed : s.turn = .disposed) :
    mayStart (events.foldl change s) = false := by
  induction events generalizing s with
  | nil => simp [mayStart, closed]
  | cons e rest ih => apply ih; cases e <;> simp [change, removeTools, withdrawProjections, closed]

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

inductive WebOp | callA | allowA | remove | callB | allowB | withdraw | callC | allowC
  deriving FromJson

private inductive Slot | idle | reviewing | done (result : Result)

private def Slot.label : Slot → String
  | .idle => "idle" | .reviewing => "review"
  | .done .ran => "ok" | .done .unknownTool => "missing" | .done .cancelled => "cancelled"

/-- An already-started review completes against the registry at dispatch time.
Disposing the turn settles only its outstanding reviews. -/
def traceSteps (ops : List WebOp) : List Json := Id.run do
  let mut s : State := {}
  let mut slots := #[Slot.idle, .idle, .idle]
  let mut rows := #[]
  for op in ops do
    match op with
    | .remove => s := removeTools s
    | .withdraw =>
      s := withdrawProjections s
      slots := slots.map fun slot => match slot with
        | .reviewing => .done .cancelled
        | previous => previous
    | .callA | .callB | .callC =>
      let id := match op with | .callA => 0 | .callB => 1 | _ => 2
      if mayStart s then
        slots := slots.modify id fun slot => match slot with
          | .idle => .reviewing
          | previous => previous
    | .allowA | .allowB | .allowC =>
      let (id, tool) := match op with
        | .allowA => (0, Tool.bash) | .allowB => (1, Tool.write) | _ => (2, Tool.read)
      slots := slots.modify id fun slot => match slot with
        | .reviewing => .done (finishAllowedReview s tool)
        | previous => previous
    let effects := slots.map fun slot => match slot with | .done .ran => 1 | _ => 0
    rows := rows.push <| Json.mkObj [("preset", toJson (if s.preset = .auto then "auto" else "danger-full-access")),
      ("registered", toJson s.bashAvailable), ("projection", toJson s.projectionsAvailable),
      ("disposed", toJson (!mayStart s)), ("slots", toJson (slots.map Slot.label)), ("effects", toJson effects)]
  return rows.toList


def browserStages (i : Input) : List Json :=
  let s : State := {}
  let removed := removeTools s
  let last := if i.stopProjections then withdrawProjections removed else removed
  let ran := fun (s : State) t => decide (finishAllowedReview s t = .ran)
  let first := ran (if i.removeDuringReview then removed else s) Tool.bash
  let row := fun (s : State) (files : List Bool) => Json.mkObj [
    ("files",toJson files),("oldReader",toJson s.projectionsAvailable),
    ("preset",toJson (if s.preset = .auto then "auto" else "danger-full-access"))]
  [row s [false,false,false], row removed [!i.removeDuringReview,false,false]] ++
    (if i.stopProjections then [row removed [first,true,false]] else []) ++
    [row last [first,true,ran last .write]] ++
    (if i.stopProjections then [row {last with projectionsAvailable := true} [first,true,false]] else [])

end Unit12
