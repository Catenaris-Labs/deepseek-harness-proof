import DshLiveApproval
import JournalRoute
import SessionRegistry
import NoticeRecovery

namespace HarnessSecurity.SdkJournal
open Lean Checkpoint DshLiveApproval

/-- The model uses distinct tokens for JS objects, independently of the
    public session id. SessionStore.flush checks this exact attachment. -/
def live (r : SessionRegistry.Registry) (s : SessionRegistry.Session) : Bool :=
  match r.attachment s.objId with
  | none => false
  | some entry => !Pure.registryReject false ((r.slot entry.session.id).any (fun e => e.token == entry.token))

theorem live_iff (r : SessionRegistry.Registry) (s : SessionRegistry.Session) :
    live r s = true ↔ ∃ e current, r.attachment s.objId = some e ∧
      r.slot e.session.id = some current ∧ current.token = e.token := by
  cases he : r.attachment s.objId with
  | none => simp [live,he]
  | some e => cases hs : r.slot e.session.id <;> simp [live,he,hs,Pure.registryReject]

structure Routing where
  sessions : SessionRegistry.Registry
  session : SessionRegistry.Session
  backend : JournalRoute.Table
  prior : List (JournalRoute.Event Json)
  states : Nat → AuditQueue.State Json
  other : List Status
  drain : Status
  handleFlush : Status

def table (b : Routing) := JournalRoute.tableAfter b.backend b.prior
def handle (b : Routing) := JournalRoute.selected (table b b.session.id)

def window (b : Routing) (w : AuditWindow) : AuditWindow :=
  { w with live := live b.sessions b.session
           writer := ((handle b).map b.states).getD {}
           listeners := .jsonl (handle b).isSome b.drain b.handleFlush :: b.other.map Listener.other }

/-- The backend does no disk work for this session's rows without a writer.
    In a registered interval its captured handle drains the session journal. -/
def acknowledged (b : Routing) (w : AuditWindow) (x : BatchAdmission.PreparedInput α)
    (q : Approval.Question) (st : Approval.Stages) : List Json :=
  match handle b with
  | none => []
  | some h =>
    let ops := (writerScript w x q st).map (JournalRoute.onWriter b.session.id h)
    (receipts (b.states h) (JournalRoute.diskTrace h (table b) ops)).flatMap Receipt.rows

theorem entry_requires_live_object (b : Routing) (w : AuditWindow) (q : Approval.Question)
    (st : Approval.Stages) (cs : List (ExecutorEntry.Instance × BatchAdmission.PreparedInput α)) (v)
    (passed : v ∈ checkpointEntries (window b w) q st cs) :
    ∃ e current, b.sessions.attachment b.session.objId = some e ∧
      b.sessions.slot e.session.id = some current ∧ current.token = e.token := by
  have next := (Bool.and_eq_true_iff.mp (List.mem_filter.mp passed).2).2
  exact (live_iff ..).mp (((flush_succeeds ..).mp ((top_level_gate ..).mp next).1).1)

theorem unowned_checkpoint (b : Routing) (w : AuditWindow) (q : Approval.Question) (st : Approval.Stages)
    (cs : List (ExecutorEntry.Instance × BatchAdmission.PreparedInput α))
    (missing : handle b = none) (active : live b.sessions b.session = true) (others : b.other = [])
    (notAborted : w.abortedAtCheckpoint = false) :
    checkpointEntries (window b w) q st cs = cs.filter (fun _ => w.openTurn && w.askedOK && w.decidedOK) ∧
    ∀ x : BatchAdmission.PreparedInput α, acknowledged b w x q st = [] := by
  constructor
  · unfold checkpointEntries
    apply List.filter_congr
    intro v _
    obtain ⟨p,x⟩ := v
    simp [window,active,missing,others,notAborted,toolNext,Pure.skipToolCheckpoint,flush,finish]
  · intro x; simp [acknowledged,missing]

/-- Reopen the body of a journal whose current header has already decoded.
    The scanner verifies the row sequence and accepts complete frames. The
    correspondence between encoded batches and plaintext is the codec contract. -/
def ReopensAt (sid : String) (older : List Json) (batches : List (List Json))
    (askPos : Nat) (ask : Json) (decisionPos : Nat) (decision : Json) : Prop :=
  ∀ (compressed : Bool) (header path canonical : String) (resolved : Option (String × String))
    (line : Json → LogScan.Bytes) (encode : List Json → LogScan.Bytes)
    (unpack : LogScan.Bytes → Option (List LogScan.Bytes)) (disk : LogScan.Bytes) (chunks : List LogScan.Bytes)
    (hb inherited : Nat) (decode : LogScan.Prefix Json → LogScan.Bytes → LogScan.Row Json)
    (finishOK : List Json → Bool),
    let rows := older ++ batches.flatten
    let rs := NoticeRecovery.records line Fork.kind rows
    NoticeRecovery.identityOK sid header path canonical resolved = true →
    unpack disk = some chunks → chunks.flatten = LogScan.wire (older.map line) →
    (∀ batch ∈ batches, ∀ f cs, unpack f = some cs → ∃ next,
      unpack (f ++ encode batch) = some next ∧ next.flatten = cs.flatten ++ LogScan.wire (batch.map line)) →
    (∀ bytes ∈ LogScan.bytesOf rs, LogScan.lf ∉ bytes) →
    LogScan.AcceptedRows decode (LogScan.start hb) rs → finishOK rows = true →
    let result := NoticeRecovery.cold compressed sid header path canonical resolved unpack
      (NoticeRecovery.appendBatches encode disk batches) hb inherited decode finishOK
    (result.bind (·[askPos]?)) = some ask ∧ (result.bind (·[decisionPos]?)) = some decision

private theorem reopen_pair (sid : String) (older : List Json) (batches : List (List Json))
    (pre mid tailRows : List Json) (ask decision : Json)
    (order : batches.flatten = pre ++ [ask] ++ mid ++ [decision] ++ tailRows) :
    ReopensAt sid older batches (older.length+pre.length) ask
      (older.length+pre.length+1+mid.length) decision := by
  intro compressed header path canonical resolved line encode unpack disk chunks hb inherited decode finishOK
    rows rs same prior old codec clean valid finish
  have cold := NoticeRecovery.readback_batches compressed sid header path canonical resolved same line Fork.kind
    encode unpack disk chunks prior older old batches hb inherited decode finishOK codec clean valid finish
  dsimp only
  rw [cold]
  simp only [Option.bind_some,order]
  constructor
  · simp [List.append_assoc]
  · let beforeDecision := older ++ pre ++ [ask] ++ mid
    have index : (beforeDecision ++ decision :: tailRows)[beforeDecision.length]? = some decision := by simp
    have pos : older.length + pre.length + 1 + mid.length = beforeDecision.length := by simp [beforeDecision]; omega
    have rowsEq : older ++ (pre ++ [ask] ++ mid ++ [decision] ++ tailRows) =
        beforeDecision ++ decision :: tailRows := by simp [beforeDecision,List.append_assoc]
    rw [rowsEq,pos]
    exact index

/-- From the actual SDK slot and its Web approval to the rows of the
    registered JSONL writer. Registration can have arbitrary prior history.
    Subsequent modeled publications and writes use this one registration. -/
theorem sdk_approval_receipts (cfg : DshSdkEvents.Config) (events : List DshSdkEvents.Event)
    (aborted settled lim : Bool) (key : String) (clients : Clients) (xs : List Change)
    (r : ExecutorEntry.Registry) (path : List Nat) (i : Nat) (parse : String → Option α)
    (empty : α) (text : String → α) (agent tools : Option Nat) (signal : Nat)
    (q : Approval.Question) (st : Approval.Stages) (p : ExecutorEntry.Instance) (x : BatchAdmission.PreparedInput α)
    (b : Routing) (w : AuditWindow) (h : Nat)
    (registered : (b.prior.reverse.findSome? (JournalRoute.rebind b.session.id)).getD
      (JournalRoute.writer (b.backend b.session.id)) = some h)
    (entered : (p,x) ∈ checkpointEntries (window b w) q st (sdkEntries cfg events aborted settled lim
      key clients xs r path i (BatchAdmission.inputOf parse empty text agent tools signal) q st)) :
    let middle := ApprovalCheckpoint.published w.between
    (∃ calls block, DshSdkDispatch.batch (DshSdkEvents.drive cfg DshSdkEvents.eof {} events) aborted settled lim = some calls ∧
      calls[i]? = some block ∧ BatchAdmission.inputOf parse empty text agent tools signal (DshSdkDispatch.inputBlock block) = x) ∧
    (∃ pre reply post n client deliveries, xs = pre ++ .reply reply :: post ∧
      (afterChanges key (initial clients) pre).clients.find? (fun row => row.2.id == reply.clientId) = some (n,client) ∧
      (afterChanges key (initial clients) pre).deliveries = some deliveries ∧ n ∈ deliveries ∧
      client.peer = reply.caller ∧ reply.aborted = false ∧ reply.interactions = "answer" ∧
      reply.kind = "owner" ∧ reply.eventId = key ∧ reply.answer = .result "allowed-once") ∧
    acknowledged b w x q st = AuditQueue.pending (b.states h) ++
      [ApprovalLog.askedRow (ApprovalLog.nativeAsk w.auditId (invocation w x)) w.log.length w.askedTime] ++
      middle ++ [ApprovalLog.decidedRow w.auditId "allowed-once" (w.log.length+1+middle.length) w.decidedTime] ++
      ApprovalCheckpoint.published w.afterDecision ∧
    ReopensAt b.session.id (b.states h).ack
      ((receipts (b.states h) (writerScript w x q st)).map Receipt.rows)
      ((b.states h).ack.length+(AuditQueue.pending (b.states h)).length)
      (ApprovalLog.askedRow (ApprovalLog.nativeAsk w.auditId (invocation w x)) w.log.length w.askedTime)
      ((b.states h).ack.length+(AuditQueue.pending (b.states h)).length+1+middle.length)
      (ApprovalLog.decidedRow w.auditId "allowed-once" (w.log.length+1+middle.length) w.decidedTime) ∧
    ∀ rc ∈ receipts (b.states h) (JournalRoute.diskTrace h (table b)
        ((writerScript w x q st).map (JournalRoute.onWriter b.session.id h))),
      rc.syscall "write" = .ok ∧ rc.syscall "file-sync" = .ok ∧
      (rc.materialized = false → rc.syscall "link" = .ok ∧ rc.syscall "session-dir-sync" = .ok) := by
  have found : handle b = some h := (JournalRoute.last_route ..).trans registered
  have source : JournalRoute.writer (table b b.session.id) = some h := by
    simpa only [handle,JournalRoute.flush_selects_event_writer] using found
  have tracked : Listener.jsonl true b.drain b.handleFlush ∈ (window b w).listeners := by simp [window,found]
  have result := sdk_checkpoint_rows cfg events aborted settled lim key clients xs r path i parse empty text
    agent tools signal q st p x (window b w) b.drain b.handleFlush tracked entered
  obtain ⟨calls,_,_,block,pre,reply,post,n,client,ds,sent,_,_,position,prepared,split,lookup,delivered,
    authorized,peer,notAborted,mode,owner,eventKey,allowed,_⟩ := (sdk_reconnect_iff ..).mp (List.mem_filter.mp entered).1
  refine ⟨⟨calls,block,sent,position,prepared⟩,⟨pre,reply,post,n,client,ds,split,lookup,delivered,authorized,
    peer,notAborted,mode,owner,eventKey,allowed⟩,?_⟩
  have shape : ((receipts (b.states h) (writerScript w x q st)).map Receipt.rows).flatten =
      AuditQueue.pending (b.states h) ++ [ApprovalLog.askedRow (ApprovalLog.nativeAsk w.auditId (invocation w x))
        w.log.length w.askedTime] ++ ApprovalCheckpoint.published w.between ++
      [ApprovalLog.decidedRow w.auditId "allowed-once" (w.log.length+1+(ApprovalCheckpoint.published w.between).length) w.decidedTime] ++
      ApprovalCheckpoint.published w.afterDecision := by
    simpa only [List.flatMap_def,window,found,Option.map_some,Option.getD_some,writerScript,invocation] using result.1
  refine ⟨?_,reopen_pair _ _ _ _ _ _ _ _ shape,?_⟩
  · simpa only [acknowledged,found,JournalRoute.projection_on_writer _ _ _ _ source,List.flatMap_def] using shape
  · simpa only [JournalRoute.projection_on_writer _ _ _ _ source,window,found,Option.map_some,Option.getD_some,
      writerScript,invocation] using result.2

end HarnessSecurity.SdkJournal
