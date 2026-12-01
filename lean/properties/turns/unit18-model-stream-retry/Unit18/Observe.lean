import Unit18.Model

/-! The semantic model's prediction of the Web retry observation for one scenario and
provider plan: the checkpoints of `traceSteps` along the wire events the plan produces,
and the final facts `judge` accepts, built from the same `trace` and `step`. -/

open Lean

namespace Unit18

structure ObserveInput where
  scenario : StreamRetryScenario
  plan : List String
  deriving FromJson

/-- The wire events of one provider plan, as the suite drives them: a retry opens the
request after each dropped stream, and a held or capped stream first sends its batch. -/
def wireOps (scenario : StreamRetryScenario) (responses : List String) : List RetryWireEvent := Id.run do
  let mut ops : List RetryWireEvent := [.open]
  let mut previous : Option String := none
  for mode in responses do
    if previous == some "drop" then ops := ops ++ [.retry]
    ops := ops ++ match mode with
      | "drop" => [.tentative, .drop]
      | "hold" => [.tentative, .stopStream]
      | "cap" => [.tentativeCapped, .cap]
      | "seed" => [.seed]
      | "recover" => [.recover]
      | "recoverDouble" => [.recoverDouble]
      | _ => [.finish]
    previous := some mode
  if scenario = .stopBackoff then ops := ops ++ [.stopBackoff]
  return ops

def observe (i : ObserveInput) : Json :=
  let scenario := i.scenario
  let (requests, finalState) := trace (plan scenario) {}
  let retries : List Nat := match scenario with
    | .initialRetry => [1]
    | .laterRetry | .exhausted | .stopBackoff => [2]
    | _ => []
  let failures : Nat := match scenario with
    | .exhausted => 2
    | .initialRetry | .laterRetry | .stopBackoff => 1
    | _ => 0
  let terminal := match finalState.phase with
    | .failed => "error:TRANSPORT"
    | .stopped => "aborted:user"
    | .truncated => "max-tokens"
    | .done => "completed"
    | _ => "unsettled"
  let batches := failures + if scenario = .stopStream ∨ scenario = .truncated then 1 else 0
  let request (r : RequestObservation) := Json.mkObj [("userCopies", toJson r.userCopies),
    ("toolsInHistory", toJson r.toolsInHistory), ("resultsInHistory", toJson r.resultsInHistory)]
  Json.mkObj [
    ("steps", toJson (traceSteps (wireOps scenario i.plan))),
    ("requests", toJson (requests.map request)),
    ("retrySteps", toJson retries),
    ("startedRetries", toJson (if scenario = .stopBackoff then 0 else retries.length)),
    ("observedBatches", toJson batches), ("failedAttempts", toJson failures),
    ("tentativeBatchesIsolated", toJson true), ("admittedUsers", toJson (1 : Nat)),
    ("calls", toJson finalState.executed), ("results", toJson finalState.executed),
    ("fileWrites", toJson (finalState.executed.map (·.raw))), ("badFileWrites", toJson (0 : Nat)),
    ("cancelClosedProvider", toJson (decide (scenario = .stopStream))),
    ("endReason", toJson terminal), ("terminalCount", toJson (1 : Nat)),
    ("visiblePromptCopies", toJson (1 : Nat)), ("visibleCorrectTerminal", toJson true)]

end Unit18
