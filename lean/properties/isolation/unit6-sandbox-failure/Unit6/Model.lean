import Model
import Lean.Data.Json


/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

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
def step (mode : SandboxMode) (s : SandboxState) (event : CommandEvent) : SandboxState :=  -- S1 S2 S3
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

def Failure.events : Failure → List CommandEvent
  | .prepareUnavailable => [.begin, .unavailable, .commandExited]
  | .missingRunner => [.begin, .prepared, .runnerMissing, .commandExited]
  | .runnerRefuses => [.begin, .prepared, .runnerRefused, .commandExited]

def settle (mode : SandboxMode) (fault : Failure) : SandboxState :=
  (replay mode {} fault.events).getLastD {}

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

/-- The observable launch chain suppresses runner-specific error detail but
    preserves the distinction between preparation, a spawn request and a completed command. -/
def launchView : CommandPhase → Model.LaunchStage
  | .idle => .idle | .preparing => .prepare | .awaitingRunner => .runner
  | .awaitingCommand => .command | .ended .completed => .success | .ended _ => .closed

def launchOp : CommandEvent → Model.LaunchOp
  | .begin => .begin | .prepared => .prepared | .unavailable => .preparationFailed
  | .runnerMissing | .runnerRefused => .runnerFailed | .runnerStarted => .started
  | .commandExited => .exited | .cancel => .cancel

end Unit6
