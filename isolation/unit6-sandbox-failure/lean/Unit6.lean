import Model
import Lean.Data.Json

open Lean

namespace Unit6

inductive SandboxMode | readOnly | workspaceWrite | dangerFullAccess
  deriving DecidableEq, FromJson

inductive Failure | prepareUnavailable | missingRunner | runnerRefuses
  deriving FromJson

inductive Spawn | raw | wrapped
  deriving DecidableEq, ToJson

inductive CommandOutcome | unavailable | cancelled | completed
  deriving DecidableEq

inductive CommandPhase | idle | preparing | awaitingRunner | awaitingCommand | ended (outcome : CommandOutcome)
  deriving DecidableEq

inductive CommandEvent
  | begin | prepared | unavailable | runnerMissing | runnerRefused | runnerStarted | commandExited | cancel
  deriving DecidableEq

structure SandboxState where
  phase : CommandPhase := .idle
  consultedSandbox : Bool := false
  spawns : List Spawn := []
  runnerStarted : Bool := false
  commandRan : Bool := false
  deriving DecidableEq

/-- A spawn records the executor's request, which can fail without starting a process.
An external event supplies the runner result; the model only governs the executor. -/
def step (mode : SandboxMode) (s : SandboxState) (event : CommandEvent) : SandboxState :=
  match s.phase, event with
  | .ended _, _ => s
  | _, .cancel => { s with phase := .ended .cancelled }
  | .idle, .begin =>
    if mode = .dangerFullAccess then
      { s with phase := .awaitingCommand, spawns := s.spawns ++ [.raw] }
    else
      { s with phase := .preparing, consultedSandbox := true }
  | .preparing, .prepared =>
    { s with phase := .awaitingRunner, spawns := s.spawns ++ [.wrapped] }
  | .preparing, .unavailable | .awaitingRunner, .runnerMissing =>
    { s with phase := .ended .unavailable }
  | .awaitingRunner, .runnerRefused =>
    { s with phase := .ended .unavailable, runnerStarted := true }
  | .awaitingRunner, .runnerStarted =>
    { s with phase := .awaitingCommand, runnerStarted := true }
  | .awaitingCommand, .commandExited =>
    { s with phase := .ended .completed, commandRan := true }
  | _, _ => s

def replay (mode : SandboxMode) (s : SandboxState) : List CommandEvent → List SandboxState
  | [] => [s]
  | event :: rest => s :: replay mode (step mode s event) rest

/-- An event can add a raw launch only in the explicit full-access mode. -/
theorem restricted_step_no_raw (mode : SandboxMode) (s : SandboxState) (event : CommandEvent)
    (confined : mode ≠ .dangerFullAccess) (prior : .raw ∉ s.spawns) :
    .raw ∉ (step mode s event).spawns := by
  cases phase : s.phase <;> cases event <;> simp_all [step]

/-- No prefix of a restricted request's trace may contain a raw launch. -/
theorem restricted_trace_no_raw (mode : SandboxMode) (events : List CommandEvent)
    (confined : mode ≠ .dangerFullAccess) :
    ∀ state ∈ replay mode {} events, .raw ∉ state.spawns := by
  have preserve (s : SandboxState) (events : List CommandEvent) (prior : .raw ∉ s.spawns) :
      ∀ state ∈ replay mode s events, .raw ∉ state.spawns := by
    induction events generalizing s with
    | nil => simpa [replay] using prior
    | cons event rest ih =>
      intro state member
      simp only [replay, List.mem_cons] at member
      rcases member with rfl | member
      · exact prior
      · exact ih _ (restricted_step_no_raw mode s event confined prior) state member
  exact preserve {} events (by simp)

/-- Adding a wrapped spawn requires successful preparation on this transition. -/
theorem wrapped_spawn_requires_preparation (mode : SandboxMode) (s : SandboxState) (event : CommandEvent)
    (before : .wrapped ∉ s.spawns) (after : .wrapped ∈ (step mode s event).spawns) :
    s.phase = .preparing ∧ event = .prepared := by
  cases phase : s.phase <;> cases event <;> simp_all [step]
  split at after <;> simp_all

private def runnerInvariant (s : SandboxState) : Prop :=
  (s.phase = .awaitingCommand ∨ s.commandRan = true) → s.runnerStarted = true

private theorem restricted_step_preserves_runner (mode : SandboxMode) (s : SandboxState) (event : CommandEvent)
    (confined : mode ≠ .dangerFullAccess) (prior : runnerInvariant s) :
    runnerInvariant (step mode s event) := by
  cases phase : s.phase <;> cases event <;> simp_all [runnerInvariant, step]

/-- In a restricted trace a command effect requires the runner to have started. -/
theorem restricted_trace_requires_runner (mode : SandboxMode) (events : List CommandEvent)
    (confined : mode ≠ .dangerFullAccess) :
    ∀ state ∈ replay mode {} events, state.commandRan = true → state.runnerStarted = true := by
  have preserve (s : SandboxState) (events : List CommandEvent) (prior : runnerInvariant s) :
      ∀ state ∈ replay mode s events, runnerInvariant state := by
    induction events generalizing s with
    | nil => simpa [replay] using prior
    | cons event rest ih =>
      intro state member
      simp only [replay, List.mem_cons] at member
      rcases member with rfl | member
      · exact prior
      · exact ih _ (restricted_step_preserves_runner mode s event confined prior) state member
  intro state member ran
  exact preserve {} events (by simp [runnerInvariant]) state member (Or.inr ran)

/-- An ended request cannot be restarted or acquire new process effects. -/
theorem terminal_trace_unchanged (mode : SandboxMode) (s : SandboxState) (outcome : CommandOutcome) (events : List CommandEvent)
    (ended : s.phase = .ended outcome) :
    ∀ state ∈ replay mode s events, state = s := by
  induction events with
  | nil => simp [replay]
  | cons event rest ih =>
    have closed : step mode s event = s := by simp [step, ended]
    intro state member
    simp only [replay, closed, List.mem_cons] at member
    exact member.elim id (ih state)

def Failure.events : Failure → List CommandEvent
  | .prepareUnavailable => [.begin, .unavailable, .commandExited]
  | .missingRunner => [.begin, .prepared, .runnerMissing, .commandExited]
  | .runnerRefuses => [.begin, .prepared, .runnerRefused, .commandExited]

def settle (mode : SandboxMode) (fault : Failure) : SandboxState :=
  (replay mode {} fault.events).getLastD {}

/-- All modeled sandbox failures settle unavailable without a command effect. -/
theorem restricted_fault_never_runs (mode : SandboxMode) (fault : Failure)
    (confined : mode ≠ .dangerFullAccess) :
    (settle mode fault).phase = .ended .unavailable ∧ (settle mode fault).commandRan = false := by
  cases fault <;> simp [settle, Failure.events, replay, step, confined]

/-- A late event cannot revive a command that failed before launch. -/
theorem restricted_fault_stays_closed (mode : SandboxMode) (fault : Failure) (events : List CommandEvent)
    (confined : mode ≠ .dangerFullAccess) :
    ∀ state ∈ replay mode (settle mode fault) events, state.commandRan = false := by
  have failure := restricted_fault_never_runs mode fault confined
  intro state member
  rw [terminal_trace_unchanged mode _ .unavailable events failure.1 state member]
  exact failure.2

/-- The explicit full-access control receives no sandbox preparation and
observes a raw launch and the fixture's successful command completion. -/
theorem full_access_control (fault : Failure) :
    (settle .dangerFullAccess fault).consultedSandbox = false ∧
    (settle .dangerFullAccess fault).spawns = [.raw] ∧
    (settle .dangerFullAccess fault).commandRan = true := by
  cases fault <;> simp [settle, Failure.events, replay, step]

structure SandboxInput where
  mode : SandboxMode
  fault : Failure
  deriving FromJson

structure SandboxOutput where
  consultedSandbox : Bool
  spawns : List Spawn
  runnerStarted : Bool
  commandRan : Bool
  unavailable : Bool
  deriving ToJson

def semantics (input : SandboxInput) : SandboxOutput :=
  let s := settle input.mode input.fault
  ⟨s.consultedSandbox, s.spawns, s.runnerStarted, s.commandRan, s.phase == .ended .unavailable⟩

/-- The first launch is raw only in explicit full-access mode. -/
def sharedRefinement : Smh.FnRefinement
    (fun full => Model.acceptedValue full Spawn.raw) (fun mode => (step mode {} .begin).spawns) where
  input := fun mode => decide (mode = .dangerFullAccess)
  output := Option.toList
  agrees := by
    intro x
    cases x <;> rfl

/-- The observable launch chain suppresses runner-specific error detail but
    preserves the distinction between preparation, a spawn request and a completed command. -/
def launchView : CommandPhase → Model.LaunchStage
  | .idle => .idle | .preparing => .prepare | .awaitingRunner => .runner
  | .awaitingCommand => .command | .ended .completed => .success | .ended _ => .closed

def launchOp : CommandEvent → Model.LaunchOp
  | .begin => .begin | .prepared => .prepared | .unavailable => .preparationFailed
  | .runnerMissing | .runnerRefused => .runnerFailed | .runnerStarted => .started
  | .commandExited => .exited | .cancel => .cancel

def launchRefinement (mode : SandboxMode) : Smh.Refinement
    (⟨{},step mode⟩ : Smh.Machine SandboxState CommandEvent) (Model.launchStages (mode == .dangerFullAccess)) where
  state s := launchView s.phase
  event e := some (launchOp e)
  init := rfl
  step s e := by
    obtain ⟨p,consult,spawns,runner,ran⟩ := s
    cases p <;> cases mode <;> cases e <;> first | rfl | (rename_i o; cases o <;> rfl)

/-- Use the same restricted-executor inputs for a live registered call and the unit reducer. -/
def sessionLaunch (k : Model.CardOccurrence) (initial : Model.SessionState)
    (active : Model.liveOccurrence initial k = true) (idle : initial.services.launch k = .idle) :
    Smh.Refinement (Model.sessionProtocol initial (fun op => .service (.launch k (launchOp op))))
      (⟨.idle,fun p e => (Model.launchStages false).step p (launchOp e)⟩ : Smh.Machine Model.LaunchStage _) where
  state s := if Model.liveOccurrence s k then s.services.launch k else .closed
  event := some
  init := by simp [Model.sessionProtocol,active,idle]
  step s e := by cases h : Model.liveOccurrence s k <;>
    simp [Model.sessionProtocol,Model.sessionStep,Model.serviceStep,Model.liveOccurrence] at h ⊢ <;>
    simp [h,Model.launchStages,Model.putAt]

theorem sessionLaunchMixed (k : Model.CardOccurrence) (initial : Model.SessionState)
    (active : Model.liveOccurrence initial k = true) (idle : initial.services.launch k = .idle) :
    Model.servicesSlice.Tracks ((sessionLaunch k initial active idle).state) :=
  Model.servicesSlice.tracks _ (fun _ => rfl)

private def sessionLaunchDecoder (k : Model.CardOccurrence) (initial : Model.SessionState)
    (active : Model.liveOccurrence initial k = true) (idle : initial.services.launch k = .idle) : Model.DecoderFor (sessionLaunch k initial active idle) where
  read
    | .service (.launch j .begin) => if j = k then some .begin else none
    | .service (.launch j .prepared) => if j = k then some .prepared else none
    | .service (.launch j .preparationFailed) => if j = k then some .unavailable else none
    | .service (.launch j .runnerFailed) => if j = k then some .runnerMissing else none
    | .service (.launch j .started) => if j = k then some .runnerStarted else none
    | .service (.launch j .exited) => if j = k then some .commandExited else none
    | .service (.launch j .cancel) => if j = k then some .cancel else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all [launchOp] <;> grind
  covers := by intro x; cases x <;> simp [launchOp]

def sessionLaunchExecution (k : Model.CardOccurrence) (initial : Model.SessionState)
    (active : Model.liveOccurrence initial k = true) (idle : initial.services.launch k = .idle) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution Model.servicesSlice (sessionLaunch k initial active idle) (sessionLaunchDecoder k initial active idle)) :=
  Model.protocolExecutionProjection Model.servicesSlice (sessionLaunch k initial active idle) (sessionLaunchMixed k initial active idle) (sessionLaunchDecoder k initial active idle)

theorem launchRefinementInHost (mode : SandboxMode) :
    Model.HostSubstitution (launchRefinement mode) :=
  Model.substituteInHost _

theorem sessionLaunchInHost (k : Model.CardOccurrence) (initial : Model.SessionState)
    (active : Model.liveOccurrence initial k = true) (idle : initial.services.launch k = .idle) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionLaunchExecution k initial active idle)) :=
  Model.replayInHost _

end Unit6
