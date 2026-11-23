import Model

private def decisionText : Model.ReplyDecision → String
  | .allowed => "allowed-once"
  | .rejected => "rejected"
  | .cancelled => "cancelled"

structure ClaimSchedule where
  steered : List String
  ordinary : List String
  steps : List Bool
  deriving Lean.FromJson

structure ClaimObservation where
  batch : List String
  steered : List String
  ordinary : List String
  deriving Lean.ToJson

def replayClaims (input : ClaimSchedule) : Smh.Steps ClaimObservation :=
  let machine := Model.inboxClaims input.steered input.ordinary
  let observe := fun (queues : List String × List String) atTurn =>
    let batch := (Model.claimInbox atTurn queues.1 queues.2).1
    let remaining := machine.step queues atTurn
    (⟨batch, remaining.1, remaining.2⟩ : ClaimObservation)
  ⟨machine.replay observe input.steps⟩

structure SettledCard where
  key : Model.CardOccurrence
  failed : Bool
  values : List String
  deriving Lean.FromJson

/-- Each checkpoint is the completed declaration/start/result prefix supplied
    to the UI assembler. The observed rows come entirely from the keyed state. -/
def replayCards {κ : Type} [DecidableEq κ] (key : Model.CardOccurrence → κ) (input : Smh.Steps SettledCard) : Smh.Steps Lean.Json := Id.run do
  let machine := Model.cards key (Bool × List String)
  let mut slots := machine.init
  let mut declared := #[]
  let mut snapshots := #[]
  for c in input.steps do
    declared := declared.push c.key
    slots := machine.runFrom slots [.declare c.key, .settle c.key (c.failed, c.values)]
    let rows := (Model.visibleRows declared.toList key slots).map fun (key, failed, values) =>
      Lean.Json.mkObj [("turn", Lean.toJson key.turn), ("id", Lean.toJson key.callId),
        ("state", Lean.toJson (if failed then "error" else "ok")), ("values", Lean.toJson values)]
    snapshots := snapshots.push (Lean.toJson rows)
  return ⟨snapshots.toList⟩

structure RecoveryTrace where
  prompt : Model.PromptIdentity
  steps : List Model.ClaimRecoveryOp
  deriving Lean.FromJson

def replayRecovery (restore : Bool) (input : RecoveryTrace) : Smh.Steps Lean.Json :=
  let machine := Model.promptJournal restore
  let observe := fun s e =>
    let place := machine.step s e
    let (receipt, appended) : Option Bool × Option Nat := match e with
      | .submit => (some true, some (if s = .unseen then 1 else 0))
      | _ => (none, none)
    Lean.Json.mkObj [("receipt", Lean.toJson receipt), ("appended", Lean.toJson appended),
      ("queued", Lean.toJson (if place = .queued then [input.prompt] else [])),
      ("users", Lean.toJson (if place = .recorded then [input.prompt] else []))]
  ⟨machine.replay observe input.steps⟩

inductive ChildStopAction | stop | answer | finish | policyReject
  deriving Lean.FromJson

structure ChildStopTrace where
  key : Model.InvocationKey
  value : String
  steps : List ChildStopAction
  deriving Lean.FromJson

def replaySystem (input : ChildStopTrace) : Smh.Steps Lean.Json :=
  let machine := Model.system (Model.initialSystem ([] : List String) [])
  let events := input.steps.map fun op => match op with
    | .stop => Model.SystemEvent.stop input.key
    | .answer => .answer ⟨input.key, .allowed, []⟩
    | .policyReject => .answer ⟨input.key, .rejected, []⟩
    | .finish => .finish input.key input.value
  let observe := fun s e =>
    let after := machine.step s e
    let child := after.children input.key
    let phase := match child with
      | .running => "running" | .stopping => "stopping"
      | .aborted => "aborted" | .completed _ => "completed"
    Lean.Json.mkObj [("phase", Lean.toJson phase),
      ("decisions", Lean.toJson (((after.decisions input.key).map decisionText).toList)),
      ("notices", Lean.toJson ((Model.childNotice input.key.sessionId child).toList))]
  ⟨machine.replay observe events⟩

def main : List String → IO Unit
  | ["system"] => Smh.serve replaySystem
  | ["cards"] => Smh.serve (replayCards id)
  | ["cards-raw"] => Smh.serve (replayCards Model.CardOccurrence.callId)
  | ["recovery"] => Smh.serve (replayRecovery true)
  | ["recovery-original"] => Smh.serve (replayRecovery false)
  | ["inbox"] => Smh.serve replayClaims
  | ["approvals"] => Smh.serveMachine Model.approvals fun s e =>
      e.watch.map fun k => (((Model.approvals.step s e) k).map decisionText).toList
  | _ => throw <| IO.userError "expected system, approvals, inbox, cards, cards-raw, recovery or recovery-original"
