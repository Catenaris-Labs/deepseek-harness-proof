import PromptHistory
import Checkpoint
import «PromptCheckpointProgram.types»

namespace HarnessSecurity.PromptCheckpoint
open PromptHistory AuditQueue Checkpoint Pure

structure Insertion where
  target : String
  start : Nat
  event : Event

/-- The two pending lanes immediately before a waking send. The single-message
    splice starts at Infinity, removes zero members and checks both lanes. -/
def insertion (turn next : List String) (steer : Bool) (phase : String) (aborted : Bool)
    (seq : Nat) (m : Message) : Option Insertion :=
  let lane := pcTarget (pcAborted true phase aborted) (pcRequested steer)
  let ids := if lane = "next-turn" then (turn ++ [m.id]) ++ next else turn ++ (next ++ [m.id])
  if ids.Nodup then some ⟨lane,if lane = "next-turn" then turn.length else next.length,
    ⟨seq,pcSpliceTag,m,[m]⟩⟩ else none

theorem insertion_iff (turn next : List String) (steer aborted : Bool) (phase : String)
    (seq : Nat) (m : Message) :
    (insertion turn next steer phase aborted seq m).isSome = true ↔
      (turn ++ next).Nodup ∧ m.id ∉ turn ++ next := by
  simp only [insertion]
  by_cases lane : pcTarget (pcAborted true phase aborted) (pcRequested steer) = "next-turn" <;> simp [lane,List.nodup_append,List.nodup_cons] <;> grind

theorem inserted_evidence (turn next : List String) (steer aborted : Bool) (phase : String)
    (seq : Nat) (m : Message) (i : Insertion) (placed : insertion turn next steer phase aborted seq m = some i) :
    i.event.seq = seq ∧ i.event.tag = "agent/inbox/spliced" ∧ i.event.inserted = [m] ∧
    i.target = (if steer && (phase == "idle" || !aborted) then "next-step" else "next-turn") ∧
    i.start = (if i.target = "next-turn" then turn.length else next.length) := by
  simp only [insertion] at placed
  split at placed <;> simp_all [pcTarget,pcAborted,pcRequested,pcSpliceTag] <;> grind

def diskState (s : State Event) (ops : List (DiskAction Event)) :=
  (ops.flatMap lowerDisk).foldl AuditQueue.step s

def laterRows (ops : List (DiskAction Event)) := (ops.flatMap lowerDisk).flatMap emitted

theorem covered_log (s : State Event) (log : List Event) (ops : List (DiskAction Event))
    (routed : history s = log) (ls : List Listener) (d h : Status)
    (owned : Listener.jsonl true d h ∈ ls) (ok : flush true (diskState s ops) ls = .ok) :
    (diskState s ops).ack = log ++ laterRows ops := by
  have good := ((flush_succeeds ..).mp ok).2 _ owned
  obtain ⟨idle,empty⟩ := empty_on_success _ _ _ good
  rw [diskState, successful_drain _ _ idle empty,routed,laterRows]

/-- Scanning only acknowledged rows recovers exactly the complete history index
    at this drain. Includes first-occurrence deduplication and the inherited boundary. -/
theorem checkpoint_recovers_index (n : Nat) (s : State Event) (log : List Event)
    (ops : List (DiskAction Event)) (routed : history s = log) (ls : List Listener) (d h : Status)
    (owned : Listener.jsonl true d h ∈ ls) (ok : flush true (diskState s ops) ls = .ok) :
    refresh n (diskState s ops).ack {} = refresh n (log ++ laterRows ops) (indexed n log) := by
  rw [covered_log _ _ _ routed _ _ _ owned ok,cold_exact,incremental_exact]

/-- Each newly recognizable request has a local, first-seen message in a batch whose
    write and file-sync returned. The inherited boundary is the same on both scans. -/
theorem newly_acknowledged (n : Nat) (s : State Event) (ops : List (DiskAction Event)) (rid : String)
    (absent : (indexed n s.ack).cache.known rid = false)
    (present : (indexed n (diskState s ops).ack).cache.known rid = true) :
    ∃ receipt ∈ receipts s ops, ∃ e ∈ receipt.rows, ∃ m,
      ((e.tag = "agent/inbox/spliced" ∧ m ∈ e.inserted) ∨ (e.tag = "user/message" ∧ m = e.single)) ∧
      n ≤ e.seq ∧ (m.kind = "user" ∨ m.kind = "retry") ∧ m.rpcId = some rid ∧
      (indexed n s.ack).cache.seen m.id = false ∧
      receipt.syscall "write" = .ok ∧ receipt.syscall "file-sync" = .ok ∧
      (receipt.materialized = false → receipt.syscall "link" = .ok ∧ receipt.syscall "session-dir-sync" = .ok) := by
  rw [diskState,ack_has_receipts] at present
  simp only [indexed,List.flatMap_append,scan,List.foldl_append] at present
  obtain old | ⟨id,fresh,hit⟩ := (scan_iff _ _ _).mp present
  · simp [indexed,scan] at absent; simp_all
  obtain ⟨pre,a,post,eq,_,key,value⟩ := (first_occurrence ..).mp hit
  have member : a ∈ ((receipts s ops).flatMap Receipt.rows).flatMap (entries n) := by rw [eq]; simp
  obtain ⟨e,he,ha⟩ := List.mem_flatMap.mp member
  obtain ⟨rc,hr,he⟩ := List.mem_flatMap.mp he
  obtain ⟨m,pr,hm⟩ := (event_membership ..).mp ha
  obtain ⟨localSeq,src,rpc⟩ := (projected_candidate ..).mp (pr ▸ value)
  have mid : m.id = id := by rw [← pr] at key; exact key
  exact ⟨rc,hr,e,he,m,hm,localSeq,src,rpc,mid ▸ fresh,syncs_before_batch_ack _ _ rc.success⟩

def queuedEvent (n : Nat) (m : Message) : Event := ⟨n,pcSpliceTag,m,[m]⟩

theorem insertion_event (turn next : List String) (steer aborted : Bool) (phase : String)
    (seq : Nat) (m : Message) (i : Insertion) (placed : insertion turn next steer phase aborted seq m = some i) :
    i.event = queuedEvent seq m := by
  simp only [insertion] at placed
  split at placed <;> simp_all [queuedEvent] <;> rw [← placed.2]

theorem publication_keeps_disk_index (s : State Event) (e : Event) (n : Nat) :
    indexed n (AuditQueue.step s (.publish e)).ack = indexed n s.ack := rfl

/-- A fresh local insertion gives the controller a duplicate receipt immediately,
    including when the routed JSONL writer still has the row only in its buffer. -/
theorem fresh_insertion (n : Nat) (log : List Event) (m : Message) (rid : String)
    (localSeq : n ≤ log.length) (kind : m.kind = "user" ∨ m.kind = "retry") (rpc : m.rpcId = some rid)
    (fresh : (indexed n log).cache.seen m.id = false) :
    (indexed n (log ++ [queuedEvent log.length m])).cache.known rid = true := by
  simp only [indexed,List.flatMap_append,scan,List.foldl_append]
  apply (scan_iff ..).mpr
  refine Or.inr ⟨m.id,fresh,?_⟩
  simp [queuedEvent,entries,pcSpliceTag,phSkip,phBatch,firstRequest,project,phSource,rpc,kind,
    Nat.not_lt.mpr localSeq]

structure Submission where
  accepted : Bool
  inserted : Option Insertion
  memory : List Event
  disk : State Event

/-- Ordinary nonempty admission with live Agent, successful content and message
    construction and a routed JSONL handle. No writer step or other producer is
    scheduled in this synchronous splice-to-return segment. -/
def submit (n : Nat) (log : List Event) (s : State Event) (rid : String) (m : Message)
    (turn next : List String) (steer : Bool) (phase : String) (aborted : Bool) : Submission :=
  if (indexed n log).cache.known rid then ⟨true,none,log,s⟩ else
  match insertion turn next steer phase aborted log.length m with
  | none => ⟨false,none,log,s⟩
  | some i => ⟨true,some i,log ++ [i.event],AuditQueue.step s (.publish i.event)⟩

theorem acceptance_before_flush (n : Nat) (log : List Event) (s : State Event) (rid : String)
    (m : Message) (turn next : List String) (steer aborted : Bool) (phase : String)
    (localSeq : n ≤ log.length) (kind : m.kind = "user" ∨ m.kind = "retry") (rpc : m.rpcId = some rid)
    (fresh : (indexed n log).cache.seen m.id = false) (unknown : (indexed n log).cache.known rid = false)
    (diskUnknown : (indexed n s.ack).cache.known rid = false)
    (unique : (turn ++ next).Nodup ∧ m.id ∉ turn ++ next) :
    let outcome := submit n log s rid m turn next steer phase aborted
    outcome.accepted = true ∧ (indexed n outcome.memory).cache.known rid = true ∧
      (indexed n outcome.disk.ack).cache.known rid = false ∧
      outcome.disk.buffered = s.buffered ++ [queuedEvent log.length m] := by
  have placed := (insertion_iff turn next steer aborted phase log.length m).mpr unique
  cases hi : insertion turn next steer phase aborted log.length m with
  | none => simp [hi] at placed
  | some i =>
    have eq := insertion_event _ _ _ _ _ _ _ _ hi
    simpa [submit,unknown,hi,eq,AuditQueue.step,diskUnknown] using
      fresh_insertion n log m rid localSeq kind rpc fresh

theorem submission_aligned (n : Nat) (log : List Event) (s : State Event)
    (rid : String) (m : Message) (turn next : List String) (steer aborted : Bool) (phase : String)
    (routed : history s = log) :
    let v := submit n log s rid m turn next steer phase aborted
    history v.disk = v.memory := by
  unfold submit
  split
  · exact routed
  · split
    · exact routed
    · simp [history_step,routed,emitted]

theorem accepted_at_checkpoint (n : Nat) (log : List Event) (s : State Event)
    (rid : String) (m : Message) (turn next : List String) (steer aborted : Bool) (phase : String)
    (ops : List (DiskAction Event)) (ls : List Listener) (d h : Status)
    (routed : history s = log) (localSeq : n ≤ log.length)
    (kind : m.kind = "user" ∨ m.kind = "retry") (rpc : m.rpcId = some rid)
    (fresh : (indexed n log).cache.seen m.id = false)
    (owned : Listener.jsonl true d h ∈ ls)
    (accepted : (submit n log s rid m turn next steer phase aborted).accepted = true)
    (ok : flush true (diskState (submit n log s rid m turn next steer phase aborted).disk ops) ls = .ok) :
    (refresh n (diskState (submit n log s rid m turn next steer phase aborted).disk ops).ack {}).cache.known rid = true := by
  have aligned := submission_aligned n log s rid m turn next steer aborted phase routed
  rw [cold_exact,covered_log _ _ ops aligned ls d h owned ok]
  apply indexed_monotone
  by_cases known : (indexed n log).cache.known rid = true
  · simp [submit,known]
  · cases ins : insertion turn next steer phase aborted log.length m with
    | none => simp [submit,known,ins] at accepted
    | some i =>
      have eq := insertion_event _ _ _ _ _ _ _ _ ins
      simpa [submit,known,ins,eq] using fresh_insertion n log m rid localSeq kind rpc fresh

/-- Stable-history admission, with the synchronous send result supplied by the
    real inbox insertion boundary. Receipts may still be affected during send. -/
def connect (env : ReceiptBinding.Inputs α) (n : Nat) (rid : String) (log : List Event)
    (placement : Option Insertion) : ReceiptBinding.Inputs α :=
  {queried env n rid log [] [] [] with send := fun content s =>
    ((env.send content s).1,placement.isSome)}

theorem controller_accepts_only_known_or_inserted (before now : ReceiptBinding.State)
    (parts : List ReceiptBinding.Part) (env : ReceiptBinding.Inputs α) (n : Nat) (log : List Event)
    (s : State Event) (rid : String) (m : Message) (turn next : List String)
    (steer aborted : Bool) (phase : String)
    (accepted : (ReceiptBinding.admit before now parts rid (connect env n rid log
      (insertion turn next steer phase aborted log.length m))).accepted = true) :
    (submit n log s rid m turn next steer phase aborted).accepted = true := by
  by_cases seen : (indexed n log).cache.known rid = true
  · simp [submit,seen]
  · cases h : insertion turn next steer phase aborted log.length m with
    | some i => simp [submit,seen,h]
    | none =>
      exfalso
      cases hx : ReceiptBinding.expand before parts with
      | none => simp [ReceiptBinding.admit,connect,queried,seen,h,hx] at accepted
      | some pair =>
        obtain ⟨resolved,ids⟩ := pair
        cases hc : env.admitContent resolved <;> cases hb : ReceiptBinding.bind now ids rid <;>
          simp [ReceiptBinding.admit,connect,queried,seen,h,hx,hc,hb] at accepted
        all_goals split at accepted <;> simp_all
        all_goals split at accepted <;> simp_all

theorem controller_checkpoint (before now : ReceiptBinding.State) (parts : List ReceiptBinding.Part)
    (env : ReceiptBinding.Inputs α) (n : Nat) (log : List Event) (s : State Event)
    (rid : String) (m : Message) (turn next : List String) (steer aborted : Bool) (phase : String)
    (ops : List (DiskAction Event)) (ls : List Listener) (d h : Status)
    (routed : history s = log) (localSeq : n ≤ log.length)
    (kind : m.kind = "user" ∨ m.kind = "retry") (rpc : m.rpcId = some rid)
    (fresh : (indexed n log).cache.seen m.id = false) (owned : Listener.jsonl true d h ∈ ls)
    (accepted : (ReceiptBinding.admit before now parts rid (connect env n rid log
      (insertion turn next steer phase aborted log.length m))).accepted = true)
    (ok : flush true (diskState (submit n log s rid m turn next steer phase aborted).disk ops) ls = .ok) :
    (refresh n (diskState (submit n log s rid m turn next steer phase aborted).disk ops).ack {}).cache.known rid = true := by
  exact accepted_at_checkpoint _ _ _ _ _ _ _ _ _ _ _ _ _ _ routed localSeq kind rpc fresh owned
    (controller_accepts_only_known_or_inserted _ _ _ _ _ _ _ _ _ _ _ _ _ _ accepted) ok

end HarnessSecurity.PromptCheckpoint
