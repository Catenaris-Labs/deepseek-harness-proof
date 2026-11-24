import Model
import Lean.Data.Json
open Lean
namespace Unit43

inductive Body where | waiting | done deriving DecidableEq
inductive ExternalResult where | pending | aborted | success deriving DecidableEq

def result : Body → Bool → ExternalResult
  | .waiting, _ => .pending
  | .done, true => .aborted
  | .done, false => .success

theorem cancellation_waits : result .waiting true = .pending := rfl
theorem finished_after_cancel : result .done true = .aborted := rfl
theorem finished_normally : result .done false = .success := rfl
/-- The external writer's committed effects survive settlement by the harness. -/
def settle (effects : List α) (b : Body) (cancel : Bool) := (effects, result b cancel)
theorem committed_effects_survive (xs : List α) (b : Body) (c : Bool) : (settle xs b c).1 = xs := rfl

inductive ExternalEvent | cancel | externalWrite (text : String) | exit
  deriving FromJson
structure Run where
  body : Body := .waiting
  cancelled : Bool := false
  effects : Model.EffectMarkers := []
  deriving DecidableEq

def step (s : Run) (e : ExternalEvent) : Run :=
  if s.body = .done then s else
    match e with
    | .cancel => {s with cancelled := true}
    | .externalWrite x => {s with effects := s.effects ++ [x]}
    | .exit => {s with body := .done}

theorem drained_run_ignores_late_events (s : Run) (events : List ExternalEvent) (done : s.body = .done) :
    events.foldl step s = s := by
  induction events with
  | nil => rfl
  | cons e rest ih => simpa [step, done] using ih

theorem cancellation_does_not_undo_external_write (s : Run) (x : String) (waiting : s.body = .waiting) :
    let next := [.cancel, .externalWrite x, .exit].foldl step s
    next.effects = s.effects ++ [x] ∧ result next.body next.cancelled = .aborted := by
  simp [step, waiting, result]
structure ExternalStopTrace where
  pendingEnds : Nat
  pendingResults : Nat
  external : List String
  code : String
  turnEnd : Model.TurnEndKind
  requests : Model.ModelRequestCount
  deriving FromJson

def judge (mode : String) (t : ExternalStopTrace) : Option String := Id.run do
  if !["stop","finish"].contains mode then return some "mode"
  let stopped := mode == "stop"
  if t.pendingEnds != 0 || t.pendingResults != 0 then return some "closed before drain"
  let middle := step ({} : Run) (.externalWrite "before")
  let afterStop := if stopped then step middle .cancel else middle
  let final := step (step afterStop (.externalWrite "after")) .exit
  let (effects,r) := settle final.effects final.body final.cancelled
  if t.external != effects then return some "wrong effects"
  if t.code != (if r == .aborted then "ABORTED" else "success") then return some "wrong result"
  if t.turnEnd != (if stopped then "aborted" else "completed") then return some "wrong terminal"
  if t.requests != (if stopped then 1 else 2) then return some "model resumed"
  return none
def predict (stop : Bool) : Json :=
  let before := step {} (.externalWrite "before")
  let middle := if stop then step before .cancel else before
  let final := step (step middle (.externalWrite "after")) .exit
  Json.mkObj [("aborted", toJson middle.cancelled), ("pending", toJson (result middle.body middle.cancelled == .pending)),
    ("effects", toJson final.effects), ("code", toJson (if result final.body final.cancelled == .aborted then "ABORTED" else "success"))]

def trace (events : List ExternalEvent) : List Json := Id.run do
  let mut run : Run := {}
  let mut rows := []
  for e in events do
    run := step run e
    let r := result run.body run.cancelled
    let codes := match r with
      | .pending => []
      | .success => ["success"]
      | .aborted => ["ABORTED"]
    let ends := match r with
      | .pending => []
      | .success => ["completed"]
      | .aborted => ["aborted"]
    rows := rows ++ [Json.mkObj [("aborted", toJson run.cancelled), ("writes", toJson run.effects),
      ("codes", toJson codes), ("ends", toJson ends)]]
  return rows

/-- The external body must finish before its terminal result is visible. -/
def sharedRefinement (b : Body) : Smh.FnRefinement
    (Model.drainResult (decide (b = .done))) (result b) where
  input := id
  output := fun r => match r with | none => .pending | some true => .success | some false => .aborted
  agrees := by
    intro x
    cases b <;> cases x <;> rfl

def asChild (s : Run) : Model.ChildPhase := match s.body, s.cancelled with
  | .waiting,false => .running | .waiting,true => .stopping
  | .done,false => .completed "" | .done,true => .aborted

/-- The body can still write while draining. Publication follows the child phase,
    independently of the external file-effect history. -/
def drainRefinement : Smh.Refinement (⟨{},step⟩ : Smh.Machine Run ExternalEvent)
    (⟨Model.ChildPhase.running, fun p finish =>
      if finish then Model.finishChild "" p else Model.stopChild p⟩ : Smh.Machine Model.ChildPhase Bool) where
  state := asChild
  event | .exit => some true | .cancel => some false | .externalWrite _ => none
  init := rfl
  step s e := by obtain ⟨body,cancelled,xs⟩ := s; cases body <;> cases cancelled <;> cases e <;> rfl

def sessionTrace (k : Model.CardOccurrence) : Smh.Refinement Model.observedSession
    (⟨Model.ChildPhase.running, fun p finish =>
      if finish then Model.finishChild "" p else Model.stopChild p⟩ : Smh.Machine Model.ChildPhase Bool) :=
  Model.observeUnit (drainRefinement) fun
    | .stop j => if j = k then some .cancel else none
    | .finish j _ => if j = k then some .exit else none
    | _ => none

def sessionProcessExit (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol (Model.sessionStep {} (.declare k ⟨"process",""⟩)) (fun exit : Bool => if exit then .finish k "" else .stop k))
    (⟨some .running,fun (st : Option Model.ChildPhase) (exit : Bool) => st.map (fun p =>
      if exit then Model.finishChild "" p else Model.stopChild p)⟩ : Smh.Machine _ Bool) where
  state s := (s.runs k).map Model.RunSlot.phase
  event := some
  init := by simp [Model.sessionProtocol,Model.sessionStep,Model.insertRun,Model.putAt]
  step s e := by
    cases e <;> cases h : s.runs k with
    | none => simp [Model.sessionProtocol,Model.sessionStep,Model.updateRun,Model.putAt,h]
    | some r => cases hph : r.phase <;> simp [Model.sessionProtocol,Model.sessionStep,Model.updateRun,Model.putAt,h,Model.RunSlot.stop,Model.stopChild,hph]

theorem sessionProcessExitMixed (k : Model.CardOccurrence) :
    Model.directorySlice.Tracks ((sessionProcessExit k).state) :=
  Model.directorySlice.tracks _ (fun _ => rfl)

private def sessionProcessExitDecoder (k : Model.CardOccurrence) : Model.DecoderFor (sessionProcessExit k) where
  read
    | .stop j => if j = k then some false else none
    | .finish j "" => if j = k then some true else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; cases x <;> simp

def sessionProcessExitExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution Model.directorySlice (sessionProcessExit k) (sessionProcessExitDecoder k)) :=
  Model.protocolExecutionProjection Model.directorySlice (sessionProcessExit k) (sessionProcessExitMixed k) (sessionProcessExitDecoder k)

theorem drainRefinementInHost :
    Model.HostSubstitution (drainRefinement) :=
  Model.substituteInHost _

theorem sessionProcessExitInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionProcessExitExecution k)) :=
  Model.replayInHost _

end Unit43
