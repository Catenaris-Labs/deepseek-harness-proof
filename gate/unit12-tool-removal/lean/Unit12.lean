import Model
import Lean.Data.Json

open Lean

namespace Unit12

inductive RegisteredTool | bash | write | read
  deriving DecidableEq

inductive ProjectionLifetime | active | disposed
  deriving DecidableEq


inductive ToolLookupResult | ran | unknownTool | cancelled
  deriving DecidableEq

structure RegistryState where
  bashAvailable : Bool := true
  projectionsAvailable : Bool := true
  turn : ProjectionLifetime := .active
  preset : Model.ReviewPreset := .auto

def removeTools (s : RegistryState) : RegistryState := { s with bashAvailable := false }

def withdrawProjections (s : RegistryState) : RegistryState :=
  { s with projectionsAvailable := false, turn := .disposed, preset := .fullAccess }

def mayStart (s : RegistryState) : Bool := decide (s.turn = .active)

def finishAllowedReview (s : RegistryState) (tool : RegisteredTool) : ToolLookupResult :=
  if !mayStart s then .cancelled
  else if tool = .bash && !s.bashAvailable then .unknownTool
  else .ran

theorem removal_keeps_review_environment (s : RegistryState) :
    (removeTools s).projectionsAvailable = s.projectionsAvailable ∧
    (removeTools s).preset = s.preset ∧ (removeTools s).turn = s.turn := by
  exact ⟨rfl, rfl, rfl⟩

theorem removed_bash_cannot_dispatch (s : RegistryState) (active : s.turn = .active) :
    finishAllowedReview (removeTools s) .bash = .unknownTool := by
  simp [finishAllowedReview, removeTools, mayStart, active]

theorem remaining_tool_can_dispatch (s : RegistryState) (tool : RegisteredTool)
    (active : s.turn = .active) (remaining : tool ≠ .bash) :
    finishAllowedReview (removeTools s) tool = .ran := by
  simp [finishAllowedReview, removeTools, mayStart, active, remaining]

theorem projection_withdrawal_closes_turn (s : RegistryState) :
    (withdrawProjections s).turn = .disposed ∧ mayStart (withdrawProjections s) = false := by
  exact ⟨rfl, rfl⟩

theorem late_review_cannot_dispatch_after_withdrawal (s : RegistryState) (tool : RegisteredTool) :
    finishAllowedReview (withdrawProjections s) tool = .cancelled := by
  simp [finishAllowedReview, withdrawProjections, mayStart]

inductive Change | removeRegistration | withdrawService

def change (s : RegistryState) : Change → RegistryState
  | .removeRegistration => removeTools s
  | .withdrawService => withdrawProjections s

theorem registrations_alone_preserve_turn (s : RegistryState) (n : Nat) :
    ((List.replicate n Change.removeRegistration).foldl change s).turn = s.turn := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, change, removeTools] using ih (removeTools s)

theorem disposed_turn_stays_closed (s : RegistryState) (events : List Change) (closed : s.turn = .disposed) :
    mayStart (events.foldl change s) = false := by
  induction events generalizing s with
  | nil => simp [mayStart, closed]
  | cons e rest ih => apply ih; cases e <;> simp [change, removeTools, withdrawProjections, closed]

structure ToolRemovalInput where
  removeDuringReview : Bool
  stopProjections : Bool
  deriving FromJson

structure RemovedToolResult extends Model.ReviewCallResult where
  id : Model.ToolCallId
  inactiveProjection : Bool
  deriving DecidableEq, FromJson

structure ToolRemovalOutput where
  removals : List String
  oldGetterInactive : Bool
  hostInactiveProjection : Bool
  reviewAbort : Option String
  retainedPreset : Option String
  oldAutoAvailable : Option Bool
  presets : List String
  reviews : List Nat
  callCount : Nat
  turnEnd : Model.TurnEndKind
  cancelCause : Option String
  results : List RemovedToolResult
  deriving FromJson

def observe (index : Nat) (result : ToolLookupResult) : RemovedToolResult :=
  let callId := s!"unit12-call-{index}"
  match result with
  | .ran => ⟨⟨true, false, none⟩, ⟨callId⟩, false⟩
  | .unknownTool => ⟨⟨false, true, some "UNKNOWN_TOOL"⟩, ⟨callId⟩, false⟩
  | .cancelled => ⟨⟨false, true, some "ABORTED_BEFORE_DISPATCH"⟩, ⟨callId⟩, false⟩

def judge (i : ToolRemovalInput) (out : ToolRemovalOutput) : Option String := do
  let initial : RegistryState := {}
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

inductive ToolWithdrawal | remove | withdraw
  deriving FromJson

abbrev ToolWithdrawalStep := Model.ReviewWebStep (Fin 3) ToolWithdrawal

instance : FromJson ToolWithdrawalStep := ⟨Model.decodeReviewStep Model.reviewSlotsABC⟩

private inductive RemovalReviewSlot | idle | reviewing | done (result : ToolLookupResult)

private def RemovalReviewSlot.label : RemovalReviewSlot → String
  | .idle => "idle" | .reviewing => "review"
  | .done .ran => "ok" | .done .unknownTool => "missing" | .done .cancelled => "cancelled"

/-- An already-started review completes against the registry at dispatch time.
Disposing the turn settles only its outstanding reviews. -/
def traceSteps (ops : List ToolWithdrawalStep) : List Json := Id.run do
  let mut s : RegistryState := {}
  let mut slots := #[RemovalReviewSlot.idle, .idle, .idle]
  let mut rows := #[]
  for op in ops do
    match op with
    | .other .remove => s := removeTools s
    | .other .withdraw =>
      s := withdrawProjections s
      slots := slots.map fun slot => match slot with
        | .reviewing => .done .cancelled
        | previous => previous
    | .start slot =>
      let id := slot.val
      if mayStart s then
        slots := slots.modify id fun slot => match slot with
          | .idle => .reviewing
          | previous => previous
    | .allow slot =>
      let id := slot.val
      let tool : RegisteredTool := match slot with | 0 => .bash | 1 => .write | 2 => .read
      slots := slots.modify id fun slot => match slot with
        | .reviewing => .done (finishAllowedReview s tool)
        | previous => previous
    let effects := slots.map fun slot => match slot with | .done .ran => 1 | _ => 0
    rows := rows.push <| Json.mkObj [("preset", toJson (if s.preset = .auto then "auto" else "danger-full-access")),
      ("registered", toJson s.bashAvailable), ("projection", toJson s.projectionsAvailable),
      ("disposed", toJson (!mayStart s)), ("slots", toJson (slots.map RemovalReviewSlot.label)), ("effects", toJson effects)]
  return rows.toList


def browserStages (i : ToolRemovalInput) : List Json :=
  let s : RegistryState := {}
  let removed := removeTools s
  let last := if i.stopProjections then withdrawProjections removed else removed
  let ran := fun (s : RegistryState) t => decide (finishAllowedReview s t = .ran)
  let first := ran (if i.removeDuringReview then removed else s) RegisteredTool.bash
  let row := fun (s : RegistryState) (files : List Bool) => Json.mkObj [
    ("files",toJson files),("oldReader",toJson s.projectionsAvailable),
    ("preset",toJson (if s.preset = .auto then "auto" else "danger-full-access"))]
  [row s [false,false,false], row removed [!i.removeDuringReview,false,false]] ++
    (if i.stopProjections then [row removed [first,true,false]] else []) ++
    [row last [first,true,ran last .write]] ++
    (if i.stopProjections then [row {last with projectionsAvailable := true} [first,true,false]] else [])

/-- Disposing the turn and removing a single registration have distinct outcomes. -/
def sharedRefinement (s : RegistryState) : Smh.FnRefinement
    (Model.afterRemoval (mayStart s)) (fun t => finishAllowedReview s t) where
  input := fun t => !(t = .bash && !s.bashAvailable)
  output := fun o => if o = "ran" then .ran else if o = "cancelled" then .cancelled else .unknownTool
  agrees := by
    intro x
    cases s with | mk a b t p => cases a <;> cases t <;> cases x <;> rfl

/-- Dropping the registration only removes that tool. Service disposal closes
    every tool slot, including slots still present in the registry. -/
def availabilityRefinement (t : RegisteredTool) : Smh.Refinement
    (⟨{},change⟩ : Smh.Machine RegistryState Change)
    (Model.firstDecision (α := Unit) none) where
  state s := if finishAllowedReview s t = .ran then none else some ()
  event | .withdrawService => some () | .removeRegistration => if t = .bash then some () else none
  init := by cases t <;> rfl
  step s e := by
    obtain ⟨available,projections,turn,preset⟩ := s
    cases t <;> cases turn <;> cases available <;> cases e <;> rfl

def sessionTrace (k : Model.CardOccurrence) (t : RegisteredTool) (name : String) : Smh.Refinement Model.observedSession
    (Model.firstDecision (α := Unit) none) :=
  Model.observeUnit (availabilityRefinement t) (Model.onSurface k fun
    | .registry n none => if n = name then some .removeRegistration else none
    | _ => none)

def providerRegistration (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol {} (fun e => .signal k (Model.SurfaceOp.registration e))) Model.registration :=
  Model.surfaceProjection k _ Model.CallSurface.registration Model.SurfaceOp.registration (rfl) (by intros; rfl)

theorem providerRegistrationMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks ((providerRegistration k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

def providerRegistrationExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine Model.registration :=
  Model.registrationsChannel.project k

theorem availabilityRefinementInHost (t : RegisteredTool) :
    Model.HostSubstitution (availabilityRefinement t) :=
  Model.substituteInHost _

theorem providerRegistrationInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (providerRegistrationExecution k)) :=
  Model.replayInHost _

end Unit12
