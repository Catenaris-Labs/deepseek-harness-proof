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
  -- fixes.series deliberately excludes the unit 4 identity-freeze patch.
  | .dispatch k b o enters => dispatchSession false s k b o enters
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

theorem rejected_signal_stutters (s : SessionState) (k : CardOccurrence) (op : SurfaceOp)
    (denied : acceptsSignal s k op = false) : sessionStep s (.signal k op) = s := by
  have unchanged : putAt s.surfaces k (s.surfaces k) = s.surfaces := by
    funext j; by_cases eq : j = k <;> simp [putAt,eq]
  have asks : decidePeer s k op = s.asks := by
    cases op <;> try rfl
    simp only [decidePeer,denied,Bool.false_eq_true,ite_false]
  simp only [sessionStep,applySignal,denied,Bool.false_eq_true,ite_false,unchanged,asks]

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

theorem original_leaves_ask_open (s : SessionState) (a : ApprovalId) :
    ((recoveryMachine false).step s .restart).asks a = s.asks a := rfl

def displayedHead (fallback : Bool) (s : RunSlot) : Option CallHead :=
  if fallback then some s.head else s.started

/-- Both policies inspect the captured version. Only the repaired read also
    keeps the response body taken at that instant. -/
def sendFile (snapshot : Bool) (digest : List UInt8 → String) (s : TransferState) : Option MediaReply := do
  let (url, original) ← s.snapshot
  if url = some (digest original) then return .ok (if snapshot then original else s.file)
  else return .redirect (digest original)

theorem send_after_replace (s : SessionState) (digest : List UInt8 → String) (replacement : List UInt8)
    (different : digest replacement ≠ digest s.file.file) :
    let url := digest s.file.file
    let cut := (sessionMachine.runFrom s [.fileEvent (.openUrl (some url)),.fileEvent (.replace replacement)]).file
    sendFile true digest cut = some (.ok s.file.file) ∧
    sendFile false digest cut = some (.ok replacement) ∧ digest replacement ≠ url := by
  exact ⟨by simp [sendFile,sessionMachine,Smh.Machine.runFrom,sessionStep,transferMachine],
         by simp [sendFile,sessionMachine,Smh.Machine.runFrom,sessionStep,transferMachine], different⟩

theorem restart_closes_pending_and_restores_header (s : SessionState) (k : CardOccurrence)
    (id : ApprovalId) (row : RunSlot) (seen : s.runs k = some row)
    (pending : s.asks id = some ⟨k,none⟩) (missing : row.result = none) (unstarted : row.started = none) :
    let cold := sessionStep s .restart
    cold.asks id = some ⟨k,some .cancelled⟩ ∧
    (cold.runs k).map RunSlot.head = some row.declared ∧
    (cold.runs k).bind RunSlot.result = some .notStarted := by
  simp [sessionStep, seen, pending, closeApproval, RunSlot.head, RunSlot.close, missing, unstarted]

theorem late_result_is_scoped (s : SessionState) (old fresh : CardOccurrence)
    (different : old ≠ fresh) (failed : Bool) (values : List String) :
    (sessionStep s (.result old failed values)).runs fresh = s.runs fresh := by
  simp [sessionStep, updateRun, putAt, Ne.symm different]

theorem late_reply_keeps_other_approval (s : SessionState) (old fresh : ApprovalId)
    (different : old ≠ fresh) (d : ReplyDecision) :
    (sessionStep s (.answer old d)).asks fresh = s.asks fresh := by
  simp [sessionStep, putAt, Ne.symm different]

theorem resubmit_keeps_claimed_message (p retry : PromptIdentity) (target : Bool)
    (same : retry.requestId = p.requestId) :
    (sessionMachine.run [.submit p target, .claim true, .restart, .submit retry target]).prompts =
      [⟨p,target,.queued⟩] := by
  cases target <;> simp [sessionMachine, Smh.Machine.run, Smh.Machine.runFrom, sessionStep,
    claimRows, promptJournal, same]

theorem opened_snapshot_survives_replacement (s : SessionState) (url : Option String) (bs : List UInt8) :
    (sessionMachine.runFrom s [.fileEvent (.openUrl url), .fileEvent (.replace bs)]).file.snapshot =
      some (url,s.file.file) := rfl

theorem captured_response_binds_bytes (digest : List UInt8 → String) (url : Option String)
    (bytes body : List UInt8) (ok : snapshotReply digest url bytes = .ok body) :
    url = some (digest body) ∧ body = bytes := by
  unfold snapshotReply at ok
  split at ok <;> simp_all

theorem close_twice (r : RunSlot) : r.close.close = r.close := by
  cases r with
  | mk head started result phase parent root =>
    cases result <;> cases started <;> cases phase <;> rfl

theorem restart_twice (s : SessionState) :
    sessionStep (sessionStep s .restart) .restart = sessionStep s .restart := by
  simp only [sessionStep, Option.map_map, List.map_map, List.map_nil, List.append_nil]
  congr 1
  · funext k; cases s.runs k <;> simp [Function.comp_def, close_twice]
  · funext id; cases s.asks id with
    | none => rfl
    | some a => cases a with | mk owner d => cases d <;> rfl
  · apply List.map_congr_left; intro r _
    cases r with | mk p b place => cases place <;> rfl

theorem stale_finish_cannot_publish_for_reused_id (s : SessionState) (old fresh : CardOccurrence)
    (distinct : old ≠ fresh) (v : String) :
    (sessionStep s (.finish old v)).runs fresh = s.runs fresh := by
  simp [sessionStep, updateRun, putAt, Ne.symm distinct]

/-- Stale messages from the retired call may interleave in any order. Their
    approval ID addresses the closed ask; their public call ID may equal the
    live sibling's when the turn or step differs. -/
inductive StaleMessage | answer (d : ReplyDecision) | result (failed : Bool) (values : List String)
  | finish (value : String)

def staleOp (k : CardOccurrence) (id : ApprovalId) : StaleMessage → SessionOp
  | .answer d => .answer id d
  | .result f vs => .result k f vs
  | .finish v => .finish k v

theorem stale_suffix_preserves_new_occurrence (s : SessionState) (old fresh : CardOccurrence)
    (a b : ApprovalId) (different : fresh ≠ old) (separate : b ≠ a)
    (events : List StaleMessage) :
    let after := (sessionProtocol s (staleOp old a)).run events
    after.runs fresh = s.runs fresh ∧ after.asks b = s.asks b := by
  induction events generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons e rest ih =>
    obtain ⟨run,ask⟩ := ih (sessionStep s (staleOp old a e))
    refine ⟨run.trans ?_,ask.trans ?_⟩ <;> cases e <;>
      simp [staleOp,sessionStep,updateRun,putAt,different,separate]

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

theorem ptc_root_and_depth (p : PtcCursor) (path : List PtcEdge) :
    let leaf := (ptcMachine p).run path
    leaf.root = p.root ∧ leaf.ancestors.length = p.ancestors.length + path.length := by
  induction path generalizing p with
  | nil => simp [ptcMachine, Smh.Machine.run, Smh.Machine.runFrom]
  | cons e es ih =>
    obtain ⟨h, length⟩ := ih (descendPtc p e)
    exact ⟨h, by simpa [ptcMachine, Smh.Machine.run, Smh.Machine.runFrom, descendPtc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using length⟩

theorem session_spawn_matches_cursor (s : SessionState) (p : PtcCursor) (r : RunSlot)
    (e : PtcEdge) (args : String) (present : s.runs p.current = some r)
    (root : r.root = p.root) (fresh : s.runs (descendPtc p e).current = none) :
    let child := descendPtc p e
    let next := sessionStep s (.spawn p.current e.ordinal e.turn e.step ⟨e.name,args⟩)
    (next.runs child.current).map (fun slot => (slot.parent, slot.root)) =
      some (child.ancestors.head?,child.root) := by
  change s.runs (childOccurrence p.current e.ordinal e.turn e.step) = none at fresh
  simp [sessionStep, present, insertRun, descendPtc, putAt, fresh, root]

/-- Route an event to its session before looking up a call occurrence or approval ID. -/
structure RoutedOp where
  session : SessionId
  op : SessionOp

def hostJournal : Smh.Machine (SessionId → SessionState) RoutedOp where
  init := fun _ => {}
  step host e := putAt host e.session (sessionStep (host e.session) e.op)

def journalProjection (watched : SessionId) : Smh.Refinement hostJournal sessionMachine where
  state host := host watched
  event e := if watched = e.session then some e.op else none
  init := rfl
  step host e := by by_cases h : watched = e.session <;> simp [hostJournal, sessionMachine, putAt, h]

/-- A path can only allocate an occurrence once. Checking freshness at each real
    allocation prevents a repeated declaration from replacing a previous owner. -/
def spawnPath (s : SessionState) (p : PtcCursor) : List PtcEdge → Option SessionState
  | [] => some s
  | e :: rest =>
    let child := descendPtc p e
    if (s.runs child.current).isSome then none else
      spawnPath (sessionStep s (.spawn p.current e.ordinal e.turn e.step ⟨e.name,e.args⟩)) child rest

theorem spawned_path_preserves_lineage (s : SessionState) (p : PtcCursor) (path : List PtcEdge)
    (r : RunSlot) (present : s.runs p.current = some r) (root : r.root = p.root)
    (parent : r.parent = p.ancestors.head?) (out : SessionState) (ran : spawnPath s p path = some out) :
    let leaf := (ptcMachine p).run path
    ∃ slot, out.runs leaf.current = some slot ∧ slot.parent = leaf.ancestors.head? ∧ slot.root = p.root := by
  induction path generalizing s p r with
  | nil => simp [spawnPath] at ran; subst out; exact ⟨r,present,parent,root⟩
  | cons e rest ih =>
    simp only [spawnPath] at ran
    split at ran
    · contradiction
    · rename_i fresh
      have empty : s.runs (descendPtc p e).current = none := by simpa using fresh
      have h := session_spawn_matches_cursor s p r e e.args present root empty
      dsimp only at h
      cases got : (sessionStep s (.spawn p.current e.ordinal e.turn e.step ⟨e.name,e.args⟩)).runs
          (descendPtc p e).current with
      | none => simp [got] at h
      | some child =>
        simp [got] at h
        exact ih _ (descendPtc p e) child got h.2 h.1 ran

end Model
