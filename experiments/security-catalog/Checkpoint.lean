import AuditQueue
import Approval

namespace HarnessSecurity.Checkpoint
open AuditQueue

inductive Status | waiting | failed | ok deriving DecidableEq, Repr

def Status.thenDo : Status → Status → Status
  | .ok, next => next
  | other, _ => other

def fsPlan (materialized : Bool) : List String :=
  if materialized then Pure.checkpointAppendOps.toList else
    Pure.checkpointFirstOps.toList.flatMap (fun s => if s = "temp-file" then Pure.checkpointTempOps.toList else [s])

/-- Calls observed up to and including the first pending or unsuccessful call.
Untracked operations, including open, close and encoding, must succeed for this trace. -/
def io (run : String → Status) : List String → List String × Status
  | [] => ([],.ok)
  | name::rest => match run name with
    | .ok => let (ops,result) := io run rest; (name::ops,result)
    | other => ([name],other)

theorem io_success (run : String → Status) (plan : List String) :
    (io run plan).2 = .ok ↔ ∀ tag ∈ plan, run tag = .ok := by
  induction plan with
  | nil => simp [io]
  | cons tag rest ih => cases h : run tag <;> simp [io,h,ih]

theorem syncs_before_batch_ack (materialized : Bool) (run : String → Status)
    (ack : (io run (fsPlan materialized)).2 = .ok) :
    run "write" = .ok ∧ run "file-sync" = .ok ∧
      (materialized = false → run "link" = .ok ∧ run "session-dir-sync" = .ok) := by
  have h := (io_success _ _).mp ack
  cases materialized <;> simp [fsPlan,Pure.checkpointAppendOps,Pure.checkpointFirstOps,Pure.checkpointTempOps] at h ⊢
  all_goals tauto

/-- A resolved drain is observed at the empty-buffer check after the awaited
mutation chain. Operations after that point may publish additional rows. -/
def drain (s : State α) (result : Status) : Status :=
  if result = .ok && (!s.flight.isNone || !s.buffered.isEmpty) then .waiting else result

inductive Listener
  | other (result : Status)
  | jsonl (owned : Bool) (drainResult handleResult : Status)

def finish (s : State α) : Listener → Status
  | .other v => v
  | .jsonl false _ _ => .ok
  | .jsonl true d h => (drain s d).thenDo h

/-- Status of the awaited allSettled. A failure can be returned only once
every callback has settled. The caller ignores the Boolean participation value. -/
def flush (live : Bool) (s : State α) (ls : List Listener) : Status :=
  if !live then .failed else
    let results := ls.map (finish s)
    if results.contains .waiting then .waiting else if results.contains .failed then .failed else .ok

theorem flush_succeeds (live : Bool) (s : State α) (ls : List Listener) :
    flush live s ls = .ok ↔ live = true ∧ ∀ l ∈ ls, finish s l = .ok := by
  cases live
  · simp [flush]
  · simp [flush]
    by_cases w : ∃ x ∈ ls, finish s x = .waiting
    · rw [ite_eq_left w]; obtain ⟨x,h,e⟩ := w
      simp; exact ⟨x,h,by simp [e]⟩
    · rw [ite_eq_right w]
      by_cases f : ∃ x ∈ ls, finish s x = .failed
      · rw [ite_eq_left f]; obtain ⟨x,h,e⟩ := f
        simp; exact ⟨x,h,by simp [e]⟩
      · rw [ite_eq_right f]; simp only [true_iff]
        intro x hx
        cases e : finish s x with
        | waiting => exact False.elim (w ⟨x,hx,e⟩)
        | failed => exact False.elim (f ⟨x,hx,e⟩)
        | ok => rfl

def toolNext (agent nested aborted : Bool) (result : Status) : Bool :=
  Pure.skipToolCheckpoint agent nested || (result == .ok && !aborted)

def modelNext (registered liveSession : Bool) (result : Status) :=
  !registered || !liveSession || result == .ok

theorem top_level_gate (aborted : Bool) (result : Status) :
    toolNext true false aborted result = true ↔ result = .ok ∧ aborted = false := by
  simp [toolNext,Pure.skipToolCheckpoint]

theorem model_gate (result : Status) : modelNext true true result = true ↔ result = .ok := by simp [modelNext]

private theorem empty_on_success (s : State α) (d h : Status) (ok : finish s (.jsonl true d h) = .ok) :
    s.flight = none ∧ s.buffered = [] := by
  cases e : s.flight <;> cases b : s.buffered <;> cases d <;> simp_all [finish,drain,Status.thenDo]

/-- At the first adapter pull for a registered live session, the acknowledged
prefix at the drain boundary contains the entire pre-existing writer history. -/
theorem model_request_prefix (s : State α) (ops : List (Action α)) (ls : List Listener)
    (d h : Status) (route : Listener.jsonl true d h ∈ ls)
    (pulled : modelNext true true (flush true (ops.foldl step s) ls) = true) :
    (ops.foldl step s).ack = history s ++ ops.flatMap emitted := by
  have finished := ((flush_succeeds _ _ _).mp ((model_gate _).mp pulled)).2 _ route
  obtain ⟨idle,empty⟩ := empty_on_success _ _ _ finished
  exact successful_drain s ops idle empty

/-- A successful writer acknowledgement prefix can grow between the drain and
the tool body, including when later writes fail and requeue their own rows. -/
private theorem ack_extends (s : State α) (ops : List (Action α)) (x : α) (h : x ∈ s.ack) :
    x ∈ (ops.foldl step s).ack := by
  induction ops generalizing s with
  | nil => exact h
  | cons op ops ih =>
    apply ih
    cases op <;> cases f : s.flight <;> cases b : s.buffered <;> simp [step,f,b,h]

theorem top_level_start_before_body (s : State (String × Nat)) (seq : Nat)
    (before after : List (Action (String × Nat))) (live aborted : Bool)
    (ls : List Listener) (d handle : Status) (route : Listener.jsonl true d handle ∈ ls)
    (gate : String) (q : Approval.Question) (st : Approval.Stages)
    (entered : (toolNext true false aborted (flush live
      (before.foldl step (step s (.publish (Pure.dshStartTag,seq)))) ls) && Approval.admitsBody gate q st) = true) :
    ("tool/call",seq) ∈ (after.foldl step (before.foldl step (step s (.publish (Pure.dshStartTag,seq))))).ack ∧
      (gate = "allow" ∨ gate = "ask" ∧ Approval.accepted q) ∧ Approval.runnable st := by
  obtain ⟨passed,body⟩ := Bool.and_eq_true_iff.mp entered
  have result := (top_level_gate _ _).mp passed
  obtain ⟨_,every⟩ := (flush_succeeds _ _ _).mp result.1
  obtain ⟨idle,empty⟩ := empty_on_success _ _ _ (every _ route)
  exact ⟨ack_extends _ after _ (tool_start_after_drain s seq before idle empty),
    (Approval.tool_body_iff _ _ _).mp body⟩


/-- One observation of the serialized JSONL writer. Failed writes requeue;
a pending write has not moved the acknowledgement prefix. -/
inductive DiskAction (α : Type)
  | publish (row : α)
  | beginWrite
  | finishWrite (materialized : Bool) (syscall : String → Status)

structure Receipt (α : Type) where
  rows : List α
  materialized : Bool
  syscall : String → Status
  success : (io syscall (fsPlan materialized)).2 = .ok

def lowerDisk : DiskAction α → List (Action α)
  | .publish x => [.publish x]
  | .beginWrite => [.beginWrite]
  | .finishWrite m f =>
    match (io f (fsPlan m)).2 with
    | .ok => [.persisted]
    | .failed => [.writeFailed]
    | .waiting => []

def issued (s : State α) : DiskAction α → List (Receipt α)
  | .finishWrite m f =>
    if h : (io f (fsPlan m)).2 = .ok then
      s.flight.toList.map (fun batch => ⟨batch,m,f,h⟩)
    else []
  | _ => []

def receipts (s : State α) : List (DiskAction α) → List (Receipt α)
  | [] => []
  | op::ops => issued s op ++ receipts ((lowerDisk op).foldl step s) ops

private theorem issued_step (s : State α) (op : DiskAction α) :
    ((lowerDisk op).foldl step s).ack = s.ack ++ (issued s op).flatMap Receipt.rows := by
  cases op with
  | publish x => simp [lowerDisk,issued,step]
  | beginWrite => cases f : s.flight <;> cases b : s.buffered <;> simp [lowerDisk,issued,step,f,b]
  | finishWrite m sys =>
    cases r : (io sys (fsPlan m)).2 <;> cases f : s.flight <;> simp [lowerDisk,issued,step,r,f]

theorem ack_has_receipts (s : State α) (ops : List (DiskAction α)) :
    ((ops.flatMap lowerDisk).foldl step s).ack = s.ack ++ (receipts s ops).flatMap Receipt.rows := by
  induction ops generalizing s with
  | nil => simp [receipts]
  | cons op ops ih =>
    simp only [List.flatMap_cons,List.foldl_append,receipts,List.flatMap_append]
    rw [ih,issued_step,List.append_assoc]

/-- Ordered contents of all new successful batches at a covering top-level
checkpoint. Equal row values already acknowledged before this trace cannot
substitute for a later occurrence in this suffix. -/
theorem top_level_receipt_contents (s : State α) (ops : List (DiskAction α)) (ls : List Listener)
    (d h : Status) (route : Listener.jsonl true d h ∈ ls) (live aborted : Bool)
    (pass : toolNext true false aborted (flush live ((ops.flatMap lowerDisk).foldl step s) ls) = true) :
    (receipts s ops).flatMap Receipt.rows = pending s ++ (ops.flatMap lowerDisk).flatMap emitted := by
  have passed := (top_level_gate _ _).mp pass
  have finished := ((flush_succeeds _ _ _).mp passed.1).2 _ route
  obtain ⟨idle,empty⟩ := empty_on_success _ _ _ finished
  have ordered := successful_drain _ _ idle empty
  rw [ack_has_receipts] at ordered
  simpa [history,List.append_assoc] using ordered

/-- The newly published occurrence belongs to a batch actually acknowledged
after publication, even if an equal record already occurred in the old prefix. -/
theorem top_level_start_has_synced_batch (s : State (String × Nat)) (seq : Nat)
    (ops : List (DiskAction (String × Nat))) (ls : List Listener) (d handle : Status)
    (route : Listener.jsonl true d handle ∈ ls) (live aborted : Bool)
    (pass : toolNext true false aborted (flush live (((ops.flatMap lowerDisk).foldl step
      (step s (.publish (Pure.dshStartTag,seq))))) ls) = true) :
    ∃ receipt ∈ receipts (step s (.publish (Pure.dshStartTag,seq))) ops,
      ("tool/call",seq) ∈ receipt.rows ∧ receipt.syscall "write" = .ok ∧ receipt.syscall "file-sync" = .ok ∧
      (receipt.materialized = false → receipt.syscall "link" = .ok ∧ receipt.syscall "session-dir-sync" = .ok) := by
  have result := (top_level_gate _ _).mp pass
  have good := ((flush_succeeds _ _ _).mp result.1).2 _ route
  obtain ⟨idle,empty⟩ := empty_on_success _ _ _ good
  have eqn := successful_drain _ _ idle empty
  rw [ack_has_receipts,history_step] at eqn
  simp only [step,history,emitted,List.append_assoc,List.append_cancel_left_eq] at eqn
  have member : ("tool/call",seq) ∈ (receipts (step s (.publish (Pure.dshStartTag,seq))) ops).flatMap Receipt.rows := by
    rw [show (receipts (step s (.publish (Pure.dshStartTag,seq))) ops).flatMap Receipt.rows = _ from eqn]
    simp [Pure.dshStartTag]
  obtain ⟨r,hr,hrow⟩ := List.mem_flatMap.mp member
  exact ⟨r,hr,hrow,syncs_before_batch_ack _ _ r.success⟩

end HarnessSecurity.Checkpoint
