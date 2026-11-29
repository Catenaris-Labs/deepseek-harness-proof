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
  atStep : Bool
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

inductive ChildStopAction | stop | answer | deny | finish | policyReject
  deriving Lean.FromJson

structure ChildStopTrace where
  key : Model.InvocationKey
  value : String
  steps : List ChildStopAction
  deriving Lean.FromJson

def replaySystem (input : ChildStopTrace) : Smh.Steps Lean.Json :=
  let k : Model.CardOccurrence := ⟨1, 1, input.key.callId⟩
  let ask : Model.ApprovalId := ⟨"observed-ask"⟩
  let initial := Model.sessionMachine.run [.declare k ⟨"probe","{}"⟩, .ask k ask]
  let events := input.steps.map fun op => match op with
    | .stop => Model.SessionOp.stop k
    | .answer => .answer ask .allowed
    | .deny | .policyReject => .answer ask .rejected
    | .finish => .finish k input.value
  let observe := fun s e => Id.run do
    let after := Model.sessionStep s e
    let some run := after.runs k | return Lean.Json.null
    let phase := match run.phase with
      | .running => "running" | .stopping => "stopping"
      | .aborted => "aborted" | .completed _ => "completed"
    return Lean.Json.mkObj [("phase", Lean.toJson phase),
      ("decisions", Lean.toJson ((((after.asks ask).bind (·.decision)).map decisionText).toList)),
      ("notices", Lean.toJson ((Model.childNotice input.key.sessionId run.phase).toList))]
  ⟨Model.sessionMachine.replayFrom observe initial events⟩

def replaySessionCards (input : Smh.Steps SettledCard) : Smh.Steps Lean.Json := Id.run do
  let mut s := Model.sessionMachine.init
  let mut order := #[]
  let mut frames := #[]
  for c in input.steps do
    if (s.runs c.key).isNone then order := order.push c.key
    s := Model.sessionMachine.runFrom s [.declare c.key ⟨"probe","{}"⟩, .start c.key ⟨"probe","{}"⟩,
      .result c.key c.failed c.values]
    let visible := order.toList.filterMap fun key => do
      let run ← s.runs key
      let .returned failed values ← run.result | none
      return Lean.Json.mkObj [("turn",Lean.toJson key.turn),("id",Lean.toJson key.callId),
        ("state",Lean.toJson (if failed then "error" else "ok")),("values",Lean.toJson values)]
    frames := frames.push (Lean.toJson visible)
  return ⟨frames.toList⟩

def replaySessionRecovery (input : RecoveryTrace) : Smh.Steps Lean.Json :=
  let events := input.steps.map fun op => match op with
    | .submit => Model.SessionOp.submit input.prompt input.atStep
    | .claim => .claim true
    | .recordUser => .recordUser input.prompt
    | .restart => .restart
  let observe := fun (s : Model.SessionState) e =>
    let rows := (Model.sessionStep s e).prompts
    let atPlace := fun p => (rows.filter (fun r => r.place == p)).map Model.PromptRow.identity
    let (receipt, appended) : Option Bool × Option Nat := match e with
      | .submit .. => (some true, some (rows.length - s.prompts.length))
      | _ => (none, none)
    Lean.Json.mkObj [("receipt",Lean.toJson receipt),("appended",Lean.toJson appended),
      ("queued",Lean.toJson (atPlace .queued)),("users",Lean.toJson (atPlace .recorded))]
  ⟨Model.sessionMachine.replay observe events⟩

inductive CutOp | submit | claim | recordUser | declare | start | ask | answer | restart deriving Lean.FromJson
structure CutSchedule where
  atStep : Bool
  steps : List CutOp
  deriving Lean.FromJson

def replayCut (patched : Bool) (i : CutSchedule) : Smh.Steps Lean.Json :=
  let p : Model.PromptIdentity := ⟨⟨"rpc"⟩, ⟨"m"⟩⟩
  let k : Model.CardOccurrence := ⟨1,1,⟨"c"⟩⟩
  let q : Model.ApprovalId := ⟨"q"⟩
  let events := i.steps.map fun e => match e with
    | .submit => Model.SessionOp.submit p i.atStep
    | .claim => .claim true
    | .recordUser => .recordUser p
    | .declare => .declare k ⟨"probe","{}"⟩
    | .start => .start k ⟨"probe","{}"⟩
    | .ask => .ask k q
    | .answer => .answer q .allowed
    | .restart => .restart
  let observe := fun s e =>
    let next := (Model.recoveryMachine patched).step s e
    let queue := fun target => (Model.queuedAt next.prompts target).map Model.PromptIdentity.messageId
    let decisions := ((next.asks q).bind (·.decision)).toList.map (fun d => (q,decisionText d))
    let results := ((next.runs k).bind (·.result)).toList.filterMap fun r => match r with
      | .unknown => some (k.callId,"TOOL_OUTCOME_UNKNOWN")
      | .notStarted => some (k.callId,"TOOL_NOT_STARTED")
      | _ => none
    Lean.Json.mkObj [("stepQueue",Lean.toJson (queue true)),("turnQueue",Lean.toJson (queue false)),
      ("decisions",Lean.toJson decisions),("results",Lean.toJson results)]
  ⟨(Model.recoveryMachine patched).replay observe events⟩

inductive HeaderOp | declare | start | restart deriving Lean.FromJson
structure HeaderSchedule where
  name : String
  arg : String
  steps : List HeaderOp
  deriving Lean.FromJson

def replayHeaders (fallback : Bool) (input : HeaderSchedule) : Smh.Steps Lean.Json :=
  let k : Model.CardOccurrence := ⟨1,1,⟨"c"⟩⟩
  let head : Model.CallHead := ⟨input.name,input.arg⟩
  let ops := input.steps.map fun o => match o with
    | .declare => Model.SessionOp.declare k head
    | .start => .start k head
    | .restart => .restart
  let observe := fun s e => Id.run do
    let some slot := (Model.sessionStep s e).runs k | return Lean.Json.null
    let some outcome := slot.result | return Lean.Json.null
    let h := Model.displayedHead fallback slot
    let code := match outcome with | .notStarted => "TOOL_NOT_STARTED" | .unknown => "TOOL_OUTCOME_UNKNOWN" | _ => ""
    return Lean.Json.mkObj [("name",Lean.toJson ((h.map (·.name)).getD "")),
      ("args",Lean.toJson ((h.map (·.args)).toList)),("errorCode",Lean.toJson code)]
  ⟨Model.sessionMachine.replay observe ops⟩

inductive JobCheckpoint | start | stop | empty | late | complete | settledAppend deriving Lean.FromJson

def replayDetachedJob (trace : Smh.Steps JobCheckpoint) : Smh.Steps Lean.Json :=
  let k : Model.CardOccurrence := ⟨1,1,⟨"held-call"⟩⟩
  let j : Model.JobId := ⟨"published"⟩
  let initial := Model.sessionMachine.run [.declare k ⟨"hold","{}"⟩]
  let ops := trace.steps.map fun step => match step with
    | .start => Model.SessionOp.signal k (.jobStarted j)
    | .stop => .stop k
    | .empty => .signal k (.job j (.append ""))
    | .late => .signal k (.job j (.append "after turn stop"))
    | .complete => .signal k (.job j .finish)
    | .settledAppend => .signal k (.job j (.append "after job settlement"))
  ⟨Model.sessionMachine.replayFrom (fun s op => Id.run do
    let after := Model.sessionStep s op
    let some (running,chunks) := (after.surfaces k).jobs j | return Lean.Json.null
    return Lean.Json.mkObj [("stopped",Lean.toJson (!Model.liveOccurrence after k)),
      ("status",Lean.toJson (if running then "running" else "completed")),("chunks",Lean.toJson chunks)]) initial ops⟩

def main : List String → IO Unit
  | ["await"] => Smh.serve (Model.AwaitWindow.replay true)
  | ["await-original"] => Smh.serve (Model.AwaitWindow.replay false)
  | ["steer"] => Smh.serve (Model.SteerRecovery.replay true)
  | ["steer-original"] => Smh.serve (Model.SteerRecovery.replay false)
  | ["headers"] => Smh.serve (replayHeaders true)
  | ["headers-original"] => Smh.serve (replayHeaders false)
  | ["session-cut"] => Smh.serve (replayCut true)
  | ["session-cut-original"] => Smh.serve (replayCut false)
  | ["process-io"] => Smh.serve Model.ProcessIO.frames
  | ["descriptors"] => Smh.serve Model.DescriptorIO.frames
  | ["file-service"] => Smh.serve Model.ServiceReplay.frames
  | ["detached-job"] => Smh.serve replayDetachedJob
  | ["system"] => Smh.serve replaySystem
  | ["cards"] => Smh.serve replaySessionCards
  | ["cards-raw"] => Smh.serve (replayCards Model.CardOccurrence.callId)
  | ["recovery"] => Smh.serve replaySessionRecovery
  | ["recovery-original"] => Smh.serve (replayRecovery false)
  | ["inbox"] => Smh.serve replayClaims
  | ["approvals"] => Smh.serveMachine Model.approvals fun s e =>
      e.watch.map fun k => (((Model.approvals.step s e) k).map decisionText).toList
  | _ => throw <| IO.userError "unknown recorded protocol"
