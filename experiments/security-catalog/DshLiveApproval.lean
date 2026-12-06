import DshSdkDispatch
import ApprovalCheckpoint

namespace HarnessSecurity.DshLiveApproval
open PiBody DshSdkDispatch DshSdkEvents DshBlockAssembly

abbrev Clients := List (Nat × EventFeed.Client)

structure OpenRequest where
  bound : Option Nat
  live : Bool
  interactions : String
  role : String
  payload : Lean.Json
  registered : Bool
  draws : List String

inductive Change
  | connect (request : OpenRequest)
  | disconnect (object : Nat)
  | cancel
  | reply (request : Submission)

structure State where
  clients : Clients
  nextObject : Nat
  deliveries : Replies.Pending

def initial (clients : Clients) : State :=
  ⟨clients,clients.foldl (fun n row => max n (row.1+1)) 0,initialDeliveries clients⟩

def opened (clients : Clients) (u : OpenRequest) :=
  EventFeed.subscribe u.bound (fun _ => u.live) (fun _ => u.interactions) (fun _ => u.role)
    u.payload u.registered (clients.map (fun row => row.2.id)) u.draws

/-- One pending gateway event. Disconnect and subscription are the synchronous
    registry effects of the iterator's finally block and its initial setup respectively. -/
def advance (key : String) (s : State) : Change → State × Option Replies.Answer
  | .connect u =>
    match opened s.clients u with
    | none => (s,none)
    | some c =>
      let cs := s.clients ++ [(s.nextObject,c)]
      let delivered := if c.answers then s.deliveries.map (· ++ [s.nextObject]) else s.deliveries
      (⟨cs,s.nextObject+1,delivered⟩,none)
  | .disconnect object =>
    ({s with clients := s.clients.filter (fun row => row.1 != object),
             deliveries := s.deliveries.map (List.filter (· != object))},none)
  | .cancel => ({s with deliveries := none},none)
  | .reply u =>
    match resolveReply s.clients u with
    | none => (s,none)
    | some (w,a) =>
      let (pending,ans) := Replies.step key s.deliveries w a
      ({s with deliveries := pending},ans)

def afterChanges (key : String) (s : State) (xs : List Change) :=
  xs.foldl (fun live op => (advance key live op).1) s

def entries (key : String) (f : Option Replies.Answer → Option β) : State → List Change → List β
  | _,[] => []
  | s,op::xs =>
    let (live,ans) := advance key s op
    (f ans).toList ++ entries key f live xs

private theorem position (key : String) (f : Option Replies.Answer → Option β) (s : State)
    (xs : List Change) (v : β) :
    v ∈ entries key f s xs ↔ ∃ pre op post, xs = pre ++ op::post ∧
      f (advance key (afterChanges key s pre) op).2 = some v := by
  induction xs generalizing s with
  | nil => simp [entries]
  | cons op tail ih =>
    simp only [entries,List.mem_append,Option.mem_toList,ih]
    constructor
    · rintro (now|⟨pre,u,post,eq,hit⟩)
      · exact ⟨[],op,tail,rfl,now⟩
      · exact ⟨op::pre,u,post,by simp [eq],hit⟩
    · rintro ⟨pre,u,post,eq,hit⟩
      cases pre with
      | nil => cases eq; exact Or.inl hit
      | cons h rest => cases eq; exact Or.inr ⟨rest,u,post,rfl,hit⟩

theorem allowed_reply_iff (key : String) (s : State) (op : Change) :
    (advance key s op).2 = some (.result "allowed-once") ↔
    ∃ u n c cs, op = .reply u ∧
      s.clients.find? (fun row => row.2.id == u.clientId) = some (n,c) ∧
      s.deliveries = some cs ∧ n ∈ cs ∧ c.peer = u.caller ∧ u.aborted = false ∧
      u.interactions = "answer" ∧ u.kind = "owner" ∧ u.eventId = key ∧ u.answer = .result "allowed-once" := by
  cases op with
  | cancel | disconnect => simp [advance]
  | connect u => cases h : opened s.clients u <;> simp [advance,h]
  | reply u =>
    cases h : s.clients.find? (fun row => row.2.id == u.clientId) with
    | none => simp [advance,resolveReply,h]
    | some p =>
      obtain ⟨n,c⟩ := p
      simp [advance,resolveReply,h,Replies.accepted_value_iff]
      grind

private def fuel (s : State) : Nat := if s.deliveries.isSome then 1 else 0

private theorem charge (key : String) (s : State) (op : Change) :
    (if (advance key s op).2.isSome then 1 else 0) + fuel (advance key s op).1 ≤ fuel s := by
  cases op with
  | cancel => simp [advance,fuel]
  | disconnect n => simp [advance,fuel]
  | connect u =>
    cases h : opened s.clients u with
    | none => simp [advance,h]
    | some c => cases b : c.answers <;> simp [advance,h,b,fuel]
  | reply u =>
    cases h : resolveReply s.clients u with
    | none => simp [advance,h]
    | some p =>
      obtain ⟨w,a⟩ := p
      simpa [advance,h,fuel] using Replies.reply_charge key s.deliveries w a

private theorem bounded (key : String) (f : Option Replies.Answer → Option β) (absent : f none = none)
    (s : State) (xs : List Change) : (entries key f s xs).length ≤ fuel s := by
  induction xs generalizing s with
  | nil => simp [entries]
  | cons op xs ih =>
    simp only [entries,List.length_append]
    have count : (f (advance key s op).2).toList.length ≤ (if (advance key s op).2.isSome then 1 else 0) := by
      cases h : (advance key s op).2 with
      | none => simp [absent]
      | some a => cases f (some a) <;> simp
    exact (Nat.add_le_add count (ih _)).trans (charge ..)

def sdkEntries (cfg : Config) (events : List Event) (aborted settled lim : Bool) (key : String)
    (clients : Clients) (xs : List Change) (r : ExecutorEntry.Registry) (path : List Nat) (i : Nat)
    (prepare : BatchAdmission.Block → BatchAdmission.PreparedInput α) (q : Approval.Question) (st : Approval.Stages) :=
  (batch (drive cfg eof {} events) aborted settled lim).toList.flatMap fun calls =>
    entries key (onReply r path calls i prepare q st) (initial clients) xs

/-- No number of replacement subscriptions, successful redeliveries or repeated
    replies can produce a second body for the same scheduled ask registration. -/
theorem sdk_reconnect_once (cfg : Config) (events : List Event) (aborted settled lim : Bool) (key : String)
    (clients : Clients) (xs : List Change) (r : ExecutorEntry.Registry) (path : List Nat) (i : Nat)
    (prepare : BatchAdmission.Block → BatchAdmission.PreparedInput α) (q : Approval.Question) (st : Approval.Stages) :
    (sdkEntries cfg events aborted settled lim key clients xs r path i prepare q st).length ≤ 1 := by
  unfold sdkEntries
  cases h : batch (drive cfg eof {} events) aborted settled lim with
  | none => simp
  | some calls =>
    simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact bounded _ _ rfl _ _

/-- Characterize entry using the client Map and delivery Set at the exact
    reply position, including variable public IDs, new peers and reused IDs. -/
theorem sdk_reconnect_iff (cfg : Config) (events : List Event) (aborted settled lim : Bool) (key : String)
    (clients : Clients) (xs : List Change) (r : ExecutorEntry.Registry) (path : List Nat) (i : Nat)
    (parse : String → Option α) (empty : α) (text : String → α) (agent tools : Option Nat) (signal : Nat)
    (q : Approval.Question) (st : Approval.Stages) (p : ExecutorEntry.Instance) (out : BatchAdmission.PreparedInput α) :
    let prepare := BatchAdmission.inputOf parse empty text agent tools signal
    let t := drive cfg eof {} events
    (p,out) ∈ sdkEntries cfg events aborted settled lim key clients xs r path i prepare q st ↔
    ∃ calls body metadata b pre u post n c cs,
      batch t aborted settled lim = some calls ∧ chunkJournal (consume t.chunks) .complete = some (body,metadata) ∧
      toolBlocks body = calls ∧ calls[i]? = some b ∧ prepare (inputBlock b) = out ∧
      xs = pre ++ .reply u::post ∧
      (afterChanges key (initial clients) pre).clients.find? (fun row => row.2.id == u.clientId) = some (n,c) ∧
      (afterChanges key (initial clients) pre).deliveries = some cs ∧ n ∈ cs ∧ c.peer = u.caller ∧
      u.aborted = false ∧ u.interactions = "answer" ∧ u.kind = "owner" ∧ u.eventId = key ∧
      u.answer = .result "allowed-once" ∧ Approval.accepted {q with raw := "allowed-once"} ∧
      Approval.runnable st ∧ ExecutorEntry.selected r path = some p ∧ (p.kind ≠ .ptc ∨ (entryCall b).name = "run_code") := by
  dsimp only
  simp only [sdkEntries,List.mem_flatMap,Option.mem_toList,position,ask_at_iff,allowed_reply_iff]
  constructor
  · rintro ⟨calls,sent,pre,op,post,split,⟨u,n,c,cs,rfl,found,live,member,peer,ab,mode,owner,id,yes⟩,accepted,ready,selected,b,pos,ptc,args⟩
    obtain ⟨_,_,_,_,_,_,body,metadata,j,filtered⟩ := (batch_iff ..).mp sent
    exact ⟨calls,body,metadata,b,pre,u,post,n,c,cs,sent,j,filtered,pos,args,split,found,live,member,
      peer,ab,mode,owner,id,yes,accepted,ready,(selected_batch_iff _ _ _ _ calls sent ..).mp selected,ptc⟩
  · rintro ⟨calls,_,_,b,pre,u,post,n,c,cs,sent,_,_,pos,args,split,found,live,member,peer,ab,mode,owner,id,yes,accepted,ready,selected,ptc⟩
    exact ⟨calls,sent,pre,.reply u,post,split,⟨u,n,c,cs,rfl,found,live,member,peer,ab,mode,owner,id,yes⟩,
      accepted,ready,(selected_batch_iff _ _ _ _ calls sent ..).mpr selected,b,pos,ptc,args⟩

/-- The last disconnect leaves an empty delivery set on the pending event.
    A successful new subscription immediately receives it under its own object. -/
theorem redeliver_after_last_disconnect (key : String) (s : State) (old : Nat)
    (u : OpenRequest) (c : EventFeed.Client) (last : s.deliveries = some [old])
    (connected : opened (s.clients.filter (fun row => row.1 != old)) u = some c)
    (answers : c.answers = true) :
    let later := afterChanges key s [.disconnect old,.connect u]
    later.deliveries = some [s.nextObject] ∧
    later.clients.find? (fun row => row.2.id == c.id) = some (s.nextObject,c) := by
  let keep := s.clients.filter (fun row => row.1 != old)
  have drawn := ((EventFeed.subscription_iff ..).mp connected).2.2.2.2.2.1
  have fresh := EventFeed.excludes_registered_id _ _ _ drawn
  have miss : keep.find? (fun row => row.2.id == c.id) = none := by
    apply List.find?_eq_none.mpr
    intro row mem
    have ne : row.2.id ≠ c.id := by
      intro eq
      exact fresh (List.mem_map.mpr ⟨row,mem,eq⟩)
    simpa using ne
  dsimp only [keep] at miss
  simp [afterChanges,advance,last,connected,answers,List.find?_append,miss]

/-- In contrast, the last eligible client explicitly returning next completes
    the gateway waterfall. Subsequent subscriptions cannot revive this ticket. -/
theorem settled_stays_closed (key : String) (s : State) (xs : List Change)
    (closed : s.deliveries = none) : (afterChanges key s xs).deliveries = none := by
  induction xs generalizing s with
  | nil => exact closed
  | cons op xs ih =>
    apply ih (advance key s op).1
    cases op with
    | disconnect | cancel => simp [advance,closed]
    | connect u =>
      cases h : opened s.clients u with
      | none => simpa [advance,h] using closed
      | some c => cases b : c.answers <;> simp [advance,h,b,closed]
    | reply u =>
      cases h : resolveReply s.clients u with
      | none => simpa [advance,h] using closed
      | some pair =>
        obtain ⟨w,a⟩ := pair
        simp [advance,h,closed,Replies.step]

theorem last_next_closes (key : String) (s : State) (u : Submission) (w : Replies.Wire) (xs : List Change)
    (resolved : resolveReply s.clients u = some (w,.next))
    (allowed : Replies.allowed w = true) (same : key = w.eventId)
    (last : s.deliveries = some [w.client]) :
    (afterChanges key s (.reply u::xs)).deliveries = none := by
  apply settled_stays_closed key (advance key s (.reply u)).1 xs
  simp [advance,resolved,Replies.step,last,allowed,same,Pure.dshIgnoreReply]

private def Fresh (s : State) := ∀ row ∈ s.clients, row.1 < s.nextObject

private theorem initial_fresh (clients : Clients) : Fresh (initial clients) := by
  suffices ∀ (n : Nat), n ≤ clients.foldl (fun x row => max x (row.1+1)) n ∧
    ∀ row ∈ clients, row.1 < clients.foldl (fun x row => max x (row.1+1)) n by
    exact (this 0).2
  induction clients with
  | nil => simp
  | cons v vs ih =>
    intro n
    have ⟨le,inside⟩ := ih (max n (v.1+1))
    simp only [List.foldl_cons,List.mem_cons]
    exact ⟨by omega,fun x h => h.elim (fun eq => by subst x; omega) (inside x)⟩

private theorem fresh_step (key : String) (s : State) (op : Change) (fresh : Fresh s) :
    Fresh (advance key s op).1 := by
  cases op with
  | cancel => exact fresh
  | disconnect k => exact fun row h => fresh row (List.mem_filter.mp h).1
  | reply u =>
    cases h : resolveReply s.clients u with
    | none => simpa [advance,h] using fresh
    | some p => obtain ⟨w,a⟩ := p; simpa [Fresh,advance,h] using fresh
  | connect u =>
    cases h : opened s.clients u with
    | none => simpa [advance,h] using fresh
    | some c =>
      intro row mem
      simp [advance,h] at mem ⊢
      rcases mem with prev|rfl
      · exact Nat.le_of_lt (fresh row prev)
      · omega

theorem new_object_fresh (key : String) (clients : Clients) (xs : List Change) :
    let s := afterChanges key (initial clients) xs
    ∀ row ∈ s.clients, row.1 < s.nextObject := by
  suffices ∀ s : State, Fresh s → Fresh (afterChanges key s xs) from this _ (initial_fresh _)
  induction xs with
  | nil => exact fun _ h => h
  | cons op xs ih => exact fun s h => ih _ (fresh_step key s op h)
private theorem shrinks (key : String) (p : Replies.Pending) (w : Replies.Wire) (a : Replies.Answer) :
    ((Replies.step key p w a).1.getD []) ⊆ p.getD [] := by
  cases p with
  | none => simp [Replies.step]
  | some cs =>
    simp only [Replies.step]
    split
    · cases a <;> simp
      split <;> simp
    · simp

def Supported (s : State) :=
  ∀ n ∈ s.deliveries.getD [], ∃ c : EventFeed.Client, (n,c) ∈ s.clients ∧ c.answers = true

private theorem initial_supported (clients : Clients) : Supported (initial clients) := by
  intro n delivered
  obtain ⟨⟨k,c⟩,eligible,eq⟩ := List.mem_map.mp delivered
  change k = n at eq
  subst k
  exact ⟨c,List.mem_filter.mp eligible⟩

private theorem supported_step (key : String) (s : State) (op : Change) (ok : Supported s) :
    Supported (advance key s op).1 := by
  cases op with
  | cancel => simp [Supported,advance]
  | disconnect k =>
    intro n hn
    cases d : s.deliveries with
    | none => simp [advance,d] at hn
    | some cs =>
      have ⟨old,ne⟩ : n ∈ cs ∧ n ≠ k := by simpa [advance,d] using hn
      obtain ⟨c,mem,eligible⟩ := ok n (by simpa [d] using old)
      exact ⟨c,by simp [advance,mem,ne],eligible⟩
  | reply u =>
    cases h : resolveReply s.clients u with
    | none => simpa [advance,h] using ok
    | some pair =>
      obtain ⟨w,a⟩ := pair
      intro n hn
      obtain ⟨c,mem,eligible⟩ := ok n (shrinks key s.deliveries w a (by simpa [advance,h] using hn))
      exact ⟨c,by simpa [advance,h] using mem,eligible⟩
  | connect u =>
    cases h : opened s.clients u with
    | none => simpa [advance,h] using ok
    | some c =>
      intro n hn
      cases d : s.deliveries with
      | none => cases b : c.answers <;> simp [advance,d,h,b] at hn
      | some cs =>
        have old (mem : n ∈ cs) : ∃ x, (n,x) ∈ s.clients ++ [(s.nextObject,c)] ∧ x.answers = true := by
          obtain ⟨x,m,yes⟩ := ok n (by simpa [d] using mem)
          exact ⟨x,List.mem_append_left _ m,yes⟩
        change ∃ x, (n,x) ∈ (advance key s (.connect u)).1.clients ∧ x.answers = true
        simp only [advance,h]
        cases b : c.answers with
        | false => exact old (by simpa [advance,h,d,b] using hn)
        | true =>
          have poss : n ∈ cs ∨ n = s.nextObject := by simpa [advance,h,d,b] using hn
          rcases poss with m|rfl
          · exact old m
          · exact ⟨c,by simp,b⟩

theorem deliveries_current (key : String) (clients : Clients) (xs : List Change) :
    Supported (afterChanges key (initial clients) xs) := by
  suffices ∀ s : State, Supported s → Supported (afterChanges key s xs) from this _ (initial_supported clients)
  induction xs with
  | nil => exact fun _ h => h
  | cons op xs ih => exact fun s h => ih _ (supported_step key s op h)


/-- The JSONL writer covering this top-level tool. Web event keys route replies;
    the approval service draws its own audit UUID when the request starts. -/
structure AuditWindow where
  writer : AuditQueue.State Lean.Json
  log : List Lean.Json
  between : ApprovalCheckpoint.Script
  afterDecision : ApprovalCheckpoint.Script
  auditId : String
  reason : Option String
  askedTime : Lean.Json
  decidedTime : Lean.Json
  openTurn : Bool
  askedOK : Bool
  decidedOK : Bool
  listeners : List Checkpoint.Listener
  live : Bool
  abortedAtCheckpoint : Bool

def invocation (w : AuditWindow) (x : BatchAdmission.PreparedInput α) : ApprovalLog.Invocation :=
  ⟨x.name,x.callId,w.reason⟩

def writerScript (w : AuditWindow) (x : BatchAdmission.PreparedInput α) (q : Approval.Question)
    (st : Approval.Stages) :=
  ApprovalCheckpoint.script w.log w.between w.afterDecision w.auditId (invocation w x)
    {q with raw := "allowed-once"} st w.askedTime w.decidedTime w.openTurn w.askedOK w.decidedOK

/-- Filter the Web-approved native slot candidates at the session commit and
    top-level checkpoint boundaries. A failed pre-commit append stops the slot. -/
def checkpointEntries (w : AuditWindow) (q : Approval.Question) (st : Approval.Stages)
    (candidates : List (ExecutorEntry.Instance × BatchAdmission.PreparedInput α)) :=
  candidates.filter fun (_,x) => w.openTurn && w.askedOK && w.decidedOK &&
    Checkpoint.toolNext true false w.abortedAtCheckpoint
      (Checkpoint.flush w.live (((writerScript w x q st).flatMap Checkpoint.lowerDisk).foldl AuditQueue.step w.writer) w.listeners)

/-- Both audit rows of this specific SDK slot occur, in order, in the newly
    acknowledged suffix at body entry. The event key, audit UUID and public
    call ID are independent. Initial buffered rows and concurrent writes count. -/
theorem sdk_checkpoint_rows (cfg : Config) (events : List Event) (aborted settled lim : Bool) (key : String)
    (clients : Clients) (xs : List Change) (r : ExecutorEntry.Registry) (path : List Nat) (i : Nat)
    (parse : String → Option α) (empty : α) (text : String → α) (agent tools : Option Nat) (signal : Nat)
    (q : Approval.Question) (st : Approval.Stages) (p : ExecutorEntry.Instance) (x : BatchAdmission.PreparedInput α)
    (w : AuditWindow) (d h : Checkpoint.Status) (route : Checkpoint.Listener.jsonl true d h ∈ w.listeners)
    (entered : (p,x) ∈ checkpointEntries w q st (sdkEntries cfg events aborted settled lim key clients xs r path i
      (BatchAdmission.inputOf parse empty text agent tools signal) q st)) :
    let rs := Checkpoint.receipts w.writer (writerScript w x q st)
    let middle := ApprovalCheckpoint.published w.between
    rs.flatMap Checkpoint.Receipt.rows = AuditQueue.pending w.writer ++
        [ApprovalLog.askedRow (ApprovalLog.nativeAsk w.auditId (invocation w x)) w.log.length w.askedTime] ++ middle ++
        [ApprovalLog.decidedRow w.auditId "allowed-once" (w.log.length+1+middle.length) w.decidedTime] ++
        ApprovalCheckpoint.published w.afterDecision ∧
      ∀ receipt ∈ rs, receipt.syscall "write" = .ok ∧ receipt.syscall "file-sync" = .ok ∧
        (receipt.materialized = false → receipt.syscall "link" = .ok ∧ receipt.syscall "session-dir-sync" = .ok) := by
  obtain ⟨slot,gate⟩ := List.mem_filter.mp entered
  obtain ⟨_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,accepted,ready,_,_⟩ :=
    (sdk_reconnect_iff ..).mp slot
  simp only [Bool.and_eq_true] at gate
  obtain ⟨⟨⟨turn,ask⟩,decision⟩,passed⟩ := gate
  let question := {q with raw := "allowed-once"}
  have body : Approval.admitsBody "ask" question st = true :=
    (Approval.tool_body_iff ..).mpr ⟨Or.inr ⟨rfl,accepted⟩,ready⟩
  obtain ⟨service,agentOK,early,policy,race,threw,_⟩ := accepted
  dsimp only at service agentOK early policy race threw
  obtain ⟨started,cancelled,_,_,_,prepared,_⟩ := ready
  have reaches : ApprovalLog.reachesService question st = true := by
    simp [ApprovalLog.reachesService,question,started,cancelled,prepared,service,agentOK]
  have normalized : ApprovalLog.outcome question = "allowed-once" := by
    simp [ApprovalLog.outcome,Approval.answer,question,early,policy,race,threw,Pure.dshNormalAnswer]
  apply ApprovalCheckpoint.approvals_synced_before_entry w.writer w.log w.between w.afterDecision w.auditId
    (invocation w x) question st w.askedTime w.decidedTime w.openTurn w.askedOK w.decidedOK w.listeners d h route
  apply Bool.and_eq_true_iff.mpr
  exact ⟨by simp [ApprovalLog.native,reaches,ApprovalLog.run,turn,ask,decision,normalized,body],passed⟩

/-- Even a synced approval pair cannot authorize the body after a different
    flush listener fails. This also covers additional listeners still pending. -/
theorem failed_listener_stops_entries (w : AuditWindow) (q : Approval.Question) (st : Approval.Stages)
    (candidates : List (ExecutorEntry.Instance × BatchAdmission.PreparedInput α))
    (failed : Checkpoint.Listener.other .failed ∈ w.listeners) :
    checkpointEntries w q st candidates = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨p,x⟩ entered
  have gate := (Bool.and_eq_true_iff.mp (List.mem_filter.mp entered).2).2
  have ok := (Checkpoint.top_level_gate ..).mp gate
  have listeners := ((Checkpoint.flush_succeeds ..).mp ok.1).2
  have impossible := listeners _ failed
  cases impossible

end HarnessSecurity.DshLiveApproval
