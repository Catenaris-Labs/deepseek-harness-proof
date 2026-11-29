import Model.System
import Model.Services
import Model.Surface
import Model.Cards
import Model.Recovery
import Model.Types


namespace Model

/-- A machine instance owns one session journal. The address identifies a declaration
    within that journal. A durable approval ID addresses its original occurrence. -/
structure CallHead where
  name : ToolName
  args : String
  deriving DecidableEq

inductive CardEnd | returned (failed : Bool) (values : List String) | notStarted | unknown | cancelled
  deriving DecidableEq

structure RunSlot where
  declared : CallHead
  started : Option CallHead := none
  result : Option CardEnd := none
  phase : ChildPhase := .running
  parent : Option CardOccurrence := none
  root : ToolCallId

def RunSlot.head (s : RunSlot) := s.started.getD s.declared

def RunSlot.stop (s : RunSlot) : RunSlot :=
  match s.phase with
  | .running | .stopping => {s with phase := .stopping, result := s.result.or (some .cancelled)}
  | _ => s

def RunSlot.close (s : RunSlot) : RunSlot :=
  {s with result := s.result.or (some (if s.started.isSome then .unknown else .notStarted)),
          phase := match s.phase with | .completed v => .completed v | _ => .aborted}

structure ApprovalRecord where
  owner : CardOccurrence
  decision : Option ReplyDecision := none
  deriving DecidableEq

structure PromptRow where
  identity : PromptIdentity
  atStep : Bool
  place : PromptLocation
  deriving DecidableEq

/-- The captured bytes are an immutable response snapshot. The path can change before send. -/
structure TransferState where
  file : List UInt8 := []
  snapshot : Option (Option String × List UInt8) := none
  deriving DecidableEq

inductive MediaReply | redirect (version : String) | ok (bytes : List UInt8)
  deriving DecidableEq

def snapshotReply (digest : List UInt8 → String) (url : Option String) (bytes : List UInt8) :=
  if url = some (digest bytes) then MediaReply.ok bytes else .redirect (digest bytes)

inductive FileEvent | replace (bytes : List UInt8) | openUrl (version : Option String)

def transferMachine : Smh.Machine TransferState FileEvent where
  init := {}
  step s
    | .replace bs => {s with file := bs}
    | .openUrl url => {s with snapshot := some (url,s.file)}

/-- Only the outstanding-ID rule of the v4 reader, on otherwise valid fixture histories. -/
structure CallLogAction where
  advertise : Bool
  id : ToolCallId
  deriving Lean.FromJson, DecidableEq

def replayable (pending : List ToolCallId) : List CallLogAction → Bool
  | [] => pending.isEmpty
  | e :: rest =>
    if e.advertise then !pending.contains e.id && replayable (e.id :: pending) rest
    else pending.contains e.id && replayable (pending.erase e.id) rest

/-- Top-level field replacements made by a trusted extension. -/
inductive HeadAssignment | name (value : ToolName) | arguments (value : String)

def applyAssignments (head : CallHead) (edits : List HeadAssignment) : CallHead :=
  edits.foldl (fun h e => match e with
    | .name n => {h with name := n}
    | .arguments a => {h with args := a}) head

/-- The pre-body and result-observer views may differ when a post hook runs. -/
structure DispatchVisit where
  logged : CallHead
  entered : Option CallHead
  observed : CallHead

def DispatchVisit.bound (v : DispatchVisit) := auditBinding v.logged v.entered v.observed

structure SessionState where
  services : Services := {}
  surfaces : CardOccurrence → CallSurface := fun _ => {}
  history : List CallLogAction := []
  outstanding : List CardOccurrence := []
  visits : CardOccurrence → Option DispatchVisit := fun _ => none
  runs : CardOccurrence → Option RunSlot := fun _ => none
  asks : ApprovalId → Option ApprovalRecord := fun _ => none
  prompts : List PromptRow := []
  file : TransferState := {}

/-- Durable queue splices made by one accepted steer, in emission order. -/
inductive SteerPart | removeCanceled | insertNextStep
  deriving DecidableEq

inductive SessionOp
  | commandWrite (k : CardOccurrence) (approval : ApprovalId) (root relative : String) (bytes : List UInt8)
  | signal (k : CardOccurrence) (op : SurfaceOp)
  | service (op : ServiceOp)
  | batch (turn step : Nat) (calls : List (ToolCallId × CallHead))
  | dispatch (k : CardOccurrence) (beforeBody afterBody : List HeadAssignment) (canEnter : CallHead → Bool)
  | declare (k : CardOccurrence) (head : CallHead)
  | spawn (parent : CardOccurrence) (ordinal turn step : Nat) (head : CallHead)
  | ask (k : CardOccurrence) (id : ApprovalId)
  | answer (id : ApprovalId) (d : ReplyDecision)
  | stop (k : CardOccurrence)
  | start (k : CardOccurrence) (head : CallHead)
  | result (k : CardOccurrence) (failed : Bool) (values : List String)
  | finish (k : CardOccurrence) (value : String)
  | submit (p : PromptIdentity) (atStep : Bool)
  | steer (message : MessageId) (part : SteerPart)
  | claim (atTurn : Bool)
  | recordUser (p : PromptIdentity)
  | restart
  | fileEvent (e : FileEvent)

def childOccurrence (parent : CardOccurrence) (n turn step : Nat) : CardOccurrence :=
  ⟨turn, step, childId parent.callId n⟩

def queuedAt (rows : List PromptRow) (atStep : Bool) :=
  (rows.filter (fun r => r.atStep == atStep && r.place == .queued)).map PromptRow.identity

def insertRun (s : SessionState) (k : CardOccurrence) (slot : RunSlot) : SessionState :=
  {s with runs := putAt s.runs k ((s.runs k).or (some slot))}

def updateRun (s : SessionState) (k : CardOccurrence) (f : RunSlot → RunSlot) : SessionState :=
  {s with runs := putAt s.runs k ((s.runs k).map f)}

def closeApproval (a : ApprovalRecord) : ApprovalRecord :=
  {a with decision := a.decision.or (some .cancelled)}

def addBatchSlot (turn step : Nat) (runs : CardOccurrence → Option RunSlot)
    (c : ToolCallId × CallHead) :=
  let k : CardOccurrence := ⟨turn,step,c.1⟩
  putAt runs k ((runs k).or (some {declared := c.2, root := c.1}))

/-- A proposal is checked as one batch before any declaration or body entry.
    The raw history retains every advertisement, including duplicates on the original writer. -/
def admitSessionBatch (checkIds : Bool) (s : SessionState) (turn step : Nat)
    (calls : List (ToolCallId × CallHead)) : SessionState :=
  let ids := calls.map Prod.fst
  if checkIds && !decide ids.Nodup then s else
    {s with
      history := s.history ++ ids.map (fun id => ⟨true,id⟩)
      outstanding := s.outstanding ++ ids.map (fun id => ⟨turn,step,id⟩)
      runs := calls.foldl (addBatchSlot turn step) s.runs}

/-- canEnter includes successful continuation, lookup and validation for the effective head.
    A failed hook or schema check can therefore leave the body unentered. -/
def dispatchSession (freeze : Bool) (s : SessionState) (k : CardOccurrence)
    (beforeBody afterBody : List HeadAssignment) (canEnter : CallHead → Bool) : SessionState :=
  {s with visits := putAt s.visits k ((s.visits k).or ((s.runs k).bind fun r =>
    if r.phase == .running && r.result.isNone then
      let candidate := if freeze then r.declared else applyAssignments r.declared beforeBody
      some ⟨r.declared, acceptedValue (canEnter candidate) candidate,
        if freeze then r.declared else applyAssignments candidate afterBody⟩
    else none))}

def claimRows (turn : Bool) : List PromptRow → List PromptRow
  | [] => []
  | r :: rs =>
    if r.place = .queued ∧ (r.atStep || turn) then
      {r with place := .claimed} :: claimRows (turn && r.atStep) rs
    else r :: claimRows turn rs

/-- Remove retains the acceptance receipt. Insert appends the same message at the
    back of the step lane. A restart expires the in-flight move in either baseline. -/
def steerRows (id : MessageId) (part : SteerPart) : List PromptRow → List PromptRow
  | [] => []
  | r :: rs =>
    if r.identity.messageId = id then
      match part with
      | .removeCanceled => (if !r.atStep && r.place == .queued then {r with place := .steering} else r) :: rs
      | .insertNextStep => if r.place = .steering then rs ++ [{r with place := .queued, atStep := true}] else r :: rs
    else r :: steerRows id part rs

def liveOccurrence (s : SessionState) (k : CardOccurrence) :=
  (s.runs k).any fun r => r.phase == .running && r.result.isNone

/-- A restricted, approval-requiring deployment. The file service supplies its
    canonical root and relative path; only resolved path segments are admitted. -/
def commandFile (root relative : String) : FileRef := ⟨.localDisk,root ++ "/" ++ relative⟩

def permittedWrite (s : SessionState) (k : CardOccurrence) (id : ApprovalId) (root relative : String) :=
  liveOccurrence s k && decide (s.services.launch k = .command) &&
    decide (s.asks id = some ⟨k,some .allowed⟩) &&
    (s.services.rootsAtLaunch k).contains root &&
    (relative.splitOn "/").all (fun part => !part.isEmpty && part != "." && part != "..")

/-- The authenticated peer and answer capability are gateway inputs. The
    session independently checks the addressed, still-pending approval. -/
def eligiblePeer (s : SessionState) (k : CardOccurrence) (peer : String) (id : ApprovalId) :=
  liveOccurrence s k && decide (s.asks id = some ⟨k,none⟩) &&
    decide (peer = (s.surfaces k).policy.issuingPeer)

@[simp] def acceptsSignal (s : SessionState) (k : CardOccurrence) : SurfaceOp → Bool
  | .ptcEnter .. | .grantLevel .. | .reservation .. | .bodyIdentity ..
  | .text .. | .callback .. | .deadline | .reviewResult .. | .jobStarted .. => liveOccurrence s k
  | .peerReply peer id owner answer => owner && answer && eligiblePeer s k peer id
  | .durableResult r => decide (k = ⟨r.turn,r.step,r.payload.id⟩) &&
      (s.runs k).any (fun slot => match slot.result with
        | some (.returned failed values) => failed == r.payload.failed && values == r.payload.values
        | some .unknown => r.payload.failed && r.payload.values == ["unknown"]
        | some .notStarted => r.payload.failed && r.payload.values == ["notStarted"]
        | some .cancelled => r.payload.failed && r.payload.values == ["cancelled"]
        | none => false)
  -- A published job uses task-owned cancellation (upstream adding-a-tool.md).
  -- Stopping the launching call only stops its wait. Settlement closes the ring.
  -- followBuffer accepts appends only on a registered running job.
  | .job .. => true
  -- Registry, guard and review-provider inputs can precede a tool declaration.
  | .registry .. | .snapshot .. | .guard .. | .review .. | .registration .. => true
  -- The producer attempt and client have their own state machines. Historical
  -- rows may arrive on reconnect before the page containing the declaration.
  | .stream .. | .panel .. | .page .. | .declarationPage .. | .startPage ..
  | .openJournal .. | .durableRow .. | .journalBytes .. | .downloadChunk ..
  | .disconnected | .reconnected => true

@[simp] def applySignal (s : SessionState) (k : CardOccurrence) (op : SurfaceOp) :=
  if acceptsSignal s k op then surfaceStep (s.surfaces k) op else s.surfaces k

@[simp] def decidePeer (s : SessionState) (k : CardOccurrence) : SurfaceOp → ApprovalId → Option ApprovalRecord
  | op@(.peerReply _ id _ _) =>
    if acceptsSignal s k op then putAt s.asks id (some ⟨k,some .allowed⟩) else s.asks
  | _ => s.asks

def sessionStep (s : SessionState) : SessionOp → SessionState
  | .commandWrite k id root path bytes =>
    {s with services := if permittedWrite s k id root path then
      serviceStep (liveOccurrence s) s.services (.store (commandFile root path) (some bytes)) else s.services}
  | .signal k op => {s with surfaces := putAt s.surfaces k (applySignal s k op), asks := decidePeer s k op}
  | .service op => {s with services := serviceStep (liveOccurrence s) s.services op}
  | .batch t n calls => admitSessionBatch true s t n calls
  | .dispatch k b o enters => dispatchSession true s k b o enters
  | .declare k h => insertRun s k {declared := h, root := k.callId}
  | .spawn p n t step h => match s.runs p with
    | none => s
    | some parent => insertRun s (childOccurrence p n t step)
        {declared := h, root := parent.root, parent := some p}
  | .ask k id =>
    if (s.runs k).any (fun r => r.phase == .running) then
      {s with asks := putAt s.asks id ((s.asks id).or (some ⟨k, none⟩))}
    else s
  | .answer id d => {s with asks := putAt s.asks id ((s.asks id).map fun a =>
      {a with decision := a.decision.or (some d)})}
  | .stop k =>
    {(updateRun s k RunSlot.stop) with
      services := stopService s.services k
      surfaces := putAt s.surfaces k (closeSurface (s.surfaces k))
      asks := fun id => (s.asks id).map fun a => if a.owner = k then closeApproval a else a}
  | .start k h => updateRun s k fun r =>
    if r.result.isNone && r.phase == .running then {r with started := r.started.or (some h)} else r
  | .result k failed vs =>
    let next := updateRun s k fun r => {r with result := r.result.or (some (.returned failed vs))}
    {next with history := if k ∈ s.outstanding then s.history ++ [⟨false,k.callId⟩] else s.history
               outstanding := s.outstanding.erase k}
  | .finish k v => updateRun s k fun r => {r with phase := finishChild v r.phase}
  | .submit p target =>
    if s.prompts.any (fun r => r.identity.requestId == p.requestId) then s
    else {s with prompts := s.prompts ++ [⟨p,target,.queued⟩]}
  | .steer id part => {s with prompts := steerRows id part s.prompts}
  | .claim turn => {s with prompts := claimRows turn s.prompts}
  | .recordUser p => {s with prompts := s.prompts.map fun r =>
      if r.identity = p && r.place == .claimed then {r with place := .recorded} else r}
  | .restart =>
    {s with surfaces := fun k => restartSurface (s.surfaces k), services := restartServices s.services, history := s.history ++ s.outstanding.map (fun k => ⟨false,k.callId⟩),
            outstanding := [], runs := fun k => (s.runs k).map RunSlot.close,
            asks := fun id => (s.asks id).map closeApproval,
            prompts := s.prompts.map fun r => {r with place := (promptJournal true).step r.place .restart},
            file := {s.file with snapshot := none}}
  | .fileEvent e => {s with file := transferMachine.step s.file e}

/-- A restricted alphabet of real session operations, with the same transition function. -/
def sessionProtocol (initial : SessionState) (encode : ε → SessionOp) : Smh.Machine SessionState ε :=
  ⟨initial, fun s e => sessionStep s (encode e)⟩

def sessionMachine : Smh.Machine SessionState SessionOp := ⟨{}, sessionStep⟩

/-- The original closer retained pending approval records and did not restore claimed prompts.
    Both versions used the same interrupted-tool closer for started calls. -/
def recoveryMachine (patched : Bool) : Smh.Machine SessionState SessionOp where
  init := {}
  step s e :=
    let next := sessionStep s e
    match e with
    | .restart => if patched then next else { next with asks := s.asks, prompts := s.prompts.map fun row =>
        { row with place := (promptJournal false).step row.place .restart } }
    | _ => next

/-- Recovery consumes a durable discard checkpoint in addition to the older session alphabet. -/
inductive RecoveryEvent
  | session (op : SessionOp)
  | discard (messageIds : List MessageId)

/-- A discarded identity stays in the deduplication index but has no remaining delivery site.
    A decision names only claims: already recorded or requeued rows keep their places. -/
def discardClaim (ids : List MessageId) (r : PromptRow) : PromptRow :=
  if r.identity.messageId ∈ ids ∧ r.place = .claimed then {r with place := .lost} else r

/-- Both closer policies can be compared on a decoded history. Actual older v4 readers
    reject the new required event before invoking either closer. -/
def durableRecovery (restore : Bool) : Smh.Machine SessionState RecoveryEvent where
  init := {}
  step s
    | .session op => (recoveryMachine restore).step s op
    | .discard ids => {s with prompts := s.prompts.map (discardClaim ids)}

def displayedHead (fallback : Bool) (s : RunSlot) : Option CallHead :=
  if fallback then some s.head else s.started

/-- Both policies inspect the captured version. Only the repaired read also
    keeps the response body taken at that instant. -/
def sendFile (snapshot : Bool) (digest : List UInt8 → String) (s : TransferState) : Option MediaReply := do
  let (url, original) ← s.snapshot
  if url = some (digest original) then return .ok (if snapshot then original else s.file)
  else return .redirect (digest original)

/-- Stale messages from the retired call may interleave in any order. Their
    approval ID addresses the closed ask; their public call ID may equal the
    live sibling's when the turn or step differs. -/
inductive StaleMessage | answer (d : ReplyDecision) | result (failed : Bool) (values : List String)
  | finish (value : String)

def staleOp (k : CardOccurrence) (id : ApprovalId) : StaleMessage → SessionOp
  | .answer d => .answer id d
  | .result f vs => .result k f vs
  | .finish v => .finish k v

/-- One cursor in a declared PTC composition. `ancestors` is most recent first. -/
structure PtcCursor where
  current : CardOccurrence
  ancestors : List CardOccurrence
  root : ToolCallId
  name : ToolName

structure PtcEdge where
  ordinal : Nat
  turn : Nat
  step : Nat
  name : ToolName
  args : String := "{}"

def descendPtc (p : PtcCursor) (e : PtcEdge) : PtcCursor :=
  ⟨childOccurrence p.current e.ordinal e.turn e.step, p.current :: p.ancestors, p.root, e.name⟩

def ptcMachine (initial : PtcCursor) : Smh.Machine PtcCursor PtcEdge := ⟨initial, descendPtc⟩

/-- Route an event to its session before looking up a call occurrence or approval ID. -/
structure RoutedOp where
  session : SessionId
  op : SessionOp

def hostJournal : Smh.Machine (SessionId → SessionState) RoutedOp where
  init := fun _ => {}
  step host e := putAt host e.session (sessionStep (host e.session) e.op)

/-- A path can only allocate an occurrence once. Checking freshness at each real
    allocation prevents a repeated declaration from replacing a previous owner. -/
def spawnPath (s : SessionState) (p : PtcCursor) : List PtcEdge → Option SessionState
  | [] => some s
  | e :: rest =>
    let child := descendPtc p e
    if (s.runs child.current).isSome then none else
      spawnPath (sessionStep s (.spawn p.current e.ordinal e.turn e.step ⟨e.name,e.args⟩)) child rest

end Model
