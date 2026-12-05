import JournalRouteUpdates
import ApprovalCheckpoint

namespace HarnessSecurity.JournalRoute
open AuditQueue Checkpoint

/-- One installed JSONL backend. Handle tokens denote object identities. -/
abbrev Table := String → Slot

def writer : Slot → Option Nat
  | .writing h => some h
  | _ => none

def selected (s : Slot) :=
  if Pure.jrSkipFlush (s == .claimed) (s == .free) then none else writer s

theorem flush_selects_event_writer (s : Slot) : selected s = writer s := by
  cases s <;> rfl

def update (t : Table) (sid : String) (op : Op) : Table :=
  fun key => if key = sid then changeSlot (t key) op else t key

/-- Exactly the operations which replace the observable event destination.
    A rejected claim and a read-handle close both leave it alone. -/
def replacement : Op → Option (Option Nat)
  | .adopt access h => if access = "write" then some (some h) else none
  | .release access => if access = "write" then some none else none
  | .rollback => some none
  | _ => none

theorem writer_after_change (s : Slot) (op : Op) :
    writer (changeSlot s op) = (replacement op).getD (writer s) := by
  cases op with
  | create | claim | rollback => cases s <;> rfl
  | adopt access h => by_cases eq : access = "write" <;> simp [changeSlot,writer,replacement,Pure.jrAdopt,eq]
  | release access => by_cases eq : access = "write" <;> simp [changeSlot,writer,replacement,Pure.jrSkipRelease,eq]

inductive Event (α : Type)
  | registry (sid : String) (op : Op)
  | publish (sid : String) (row : α)
  | beginWrite (handle : Nat)
  | finishWrite (handle : Nat) (materialized : Bool) (syscall : String → Status)

def advance (t : Table) : Event α → Table
  | .registry sid op => update t sid op
  | _ => t

def tableAfter (t : Table) (xs : List (Event α)) := xs.foldl advance t

def rebind (key : String) : Event α → Option (Option Nat)
  | .registry sid op => if sid = key then replacement op else none
  | _ => none

private theorem visible_step (t : Table) (key : String) (ev : Event α) :
    writer ((advance t ev) key) = (rebind key ev).getD (writer (t key)) := by
  cases ev with
  | registry sid op =>
    by_cases eq : sid = key
    · subst sid; simp [advance,update,rebind,writer_after_change]
    · simp [advance,update,rebind,eq,Ne.symm eq]
  | _ => rfl

/-- The last relevant write-registration, rollback, or release controls both
    listeners, for every interleaving of sessions sharing this backend. -/
theorem last_route (t : Table) (key : String) (xs : List (Event α)) :
    selected ((tableAfter t xs) key) =
      (xs.reverse.findSome? (rebind key)).getD (writer (t key)) := by
  rw [flush_selects_event_writer]
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    change writer ((tableAfter (advance t x) xs) key) = _
    rw [ih, visible_step]
    simp only [List.reverse_cons, List.findSome?_append]
    cases xs.reverse.findSome? (rebind key) <;> cases hx : rebind key x <;> simp [hx]

def forHandle (t : Table) (h : Nat) : Event α → Option (DiskAction α)
  | .registry .. => none
  | .publish sid row => if writer (t sid) = some h then some (.publish row) else none
  | .beginWrite handle => if handle = h then some .beginWrite else none
  | .finishWrite handle m f => if handle = h then some (.finishWrite m f) else none

def diskTrace (h : Nat) (t : Table) : List (Event α) → List (DiskAction α)
  | [] => []
  | x::xs => (forHandle t h x).toList ++ diskTrace h (advance t x) xs

/-- Sequence of original publications addressed to this handle at publish
    time. An equal row published twice occupies two separate positions. -/
def publications (h : Nat) (t : Table) : List (Event α) → List α
  | [] => []
  | .publish sid row::xs =>
    (if writer (t sid) = some h then [row] else []) ++ publications h t xs
  | x::xs => publications h (advance t x) xs

private theorem emission (h : Nat) (t : Table) (xs : List (Event α)) :
    ((diskTrace h t xs).flatMap lowerDisk).flatMap emitted = publications h t xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | registry sid op => simpa [diskTrace,publications,forHandle] using ih (advance t (.registry sid op))
    | publish sid row =>
      by_cases eq : writer (t sid) = some h <;>
        simp [diskTrace,publications,forHandle,advance,eq,lowerDisk,emitted,ih]
    | beginWrite k =>
      by_cases eq : k = h <;> simp [diskTrace,publications,forHandle,advance,eq,lowerDisk,emitted,ih]
    | finishWrite k m f =>
      by_cases eq : k = h <;> cases rc : (io f (fsPlan m)).2 <;>
        simp [diskTrace,publications,forHandle,advance,eq,lowerDisk,emitted,rc,ih]

/-- The flush callback captures its handle before the first await. Disk
    work and new publications may interleave with the drain through its
    empty-buffer observation. Later registry mutations cannot retarget it. -/
def gate (states : Nat → State α) (t : Table) (sid : String) (before during : List (Event α))
    (other : List Status) (d f : Status) (live aborted : Bool) : Bool :=
  match selected ((tableAfter t before) sid) with
  | none => toolNext true false aborted (flush live ({} : State α) (.jsonl false d f :: other.map Listener.other))
  | some h =>
    let ops := diskTrace h t (before ++ during)
    let s := (ops.flatMap lowerDisk).foldl step (states h)
    toolNext true false aborted (flush live s (.jsonl true d f :: other.map Listener.other))

theorem checkpoint_receipts (states : Nat → State α) (t : Table) (sid : String)
    (before during : List (Event α)) (other : List Status) (d f : Status) (live aborted : Bool)
    (h : Nat) (atFlush : (before.reverse.findSome? (rebind sid)).getD (writer (t sid)) = some h)
    (entered : gate states t sid before during other d f live aborted = true) :
    let rs := receipts (states h) (diskTrace h t (before ++ during))
    rs.flatMap Receipt.rows = pending (states h) ++ publications h t (before ++ during) ∧
      ∀ r ∈ rs, r.syscall "write" = .ok ∧ r.syscall "file-sync" = .ok ∧
        (r.materialized = false → r.syscall "link" = .ok ∧ r.syscall "session-dir-sync" = .ok) := by
  rw [gate,last_route,atFlush] at entered
  constructor
  · exact (top_level_receipt_contents _ _ _ _ _ List.mem_cons_self _ _ entered).trans
      (congrArg (pending (states h) ++ ·) (emission ..))
  · intro r _
    exact syncs_before_batch_ack _ _ r.success

private theorem publications_append (h : Nat) (t : Table) (xs ys : List (Event α)) :
    publications h t (xs ++ ys) = publications h t xs ++ publications h (tableAfter t xs) ys := by
  induction xs generalizing t with
  | nil => simp [publications,tableAfter]
  | cons x xs ih =>
    cases x <;> simp [publications,tableAfter,advance,ih,List.append_assoc]

/-- Position of one concrete publication, even when other rows compare equal
    or the session changes handles later. Handles are compared at publish and
    flush capture independently; no stability assumption between them. -/
theorem event_receipt (states : Nat → State α) (t : Table) (sid : String) (row : α)
    (pre mid during : List (Event α)) (other : List Status) (d f : Status)
    (live aborted : Bool) (h : Nat)
    (atEvent : (pre.reverse.findSome? (rebind sid)).getD (writer (t sid)) = some h)
    (atFlush : (((pre ++ .publish sid row :: mid).reverse).findSome? (rebind sid)).getD (writer (t sid)) = some h)
    (entered : gate states t sid (pre ++ .publish sid row :: mid) during other d f live aborted = true) :
    let rs := receipts (states h) (diskTrace h t ((pre ++ .publish sid row :: mid) ++ during))
    (rs.flatMap Receipt.rows)[(pending (states h)).length + (publications h t pre).length]? = some row ∧
      ∃ r ∈ rs, row ∈ r.rows ∧ r.syscall "write" = .ok ∧ r.syscall "file-sync" = .ok ∧
        (r.materialized = false → r.syscall "link" = .ok ∧ r.syscall "session-dir-sync" = .ok) := by
  dsimp only
  obtain ⟨ordered,sync⟩ := checkpoint_receipts _ _ _ _ _ _ _ _ _ _ _ atFlush entered
  have hit : writer ((tableAfter t pre) sid) = some h := by
    rw [← flush_selects_event_writer,last_route,atEvent]
  have index : ((receipts (states h) (diskTrace h t ((pre ++ .publish sid row :: mid) ++ during))).flatMap
      Receipt.rows)[(pending (states h)).length + (publications h t pre).length]? = some row := by
    rw [ordered,List.append_assoc,publications_append]
    simp [publications,hit,← List.append_assoc]
  obtain ⟨receipt,member,inRows⟩ := List.mem_flatMap.mp (List.mem_of_getElem? index)
  exact ⟨index,receipt,member,inRows,sync receipt member⟩

def unaffected (key : String) (xs : List (Event α)) : Prop :=
  ∀ x ∈ xs, rebind key x = none

theorem preserved (t : Table) (key : String) (xs : List (Event α)) (stable : unaffected key xs) :
    writer ((tableAfter t xs) key) = writer (t key) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    change writer ((tableAfter (advance t x) xs) key) = _
    rw [ih _ (fun y mem => stable y (List.mem_cons_of_mem _ mem)), visible_step, stable x List.mem_cons_self]
    rfl

/-- After write adoption there is one receipt position per publication until
    this session's next effective reassignment. An intervening failed claim,
    read-handle close, or changes on another session require no assumptions. -/
theorem receipt_after_adopt (states : Nat → State α) (t : Table) (sid : String) (h : Nat) (row : α)
    (earlier pre mid during : List (Event α)) (other : List Status) (d f : Status) (live aborted : Bool)
    (preSafe : unaffected sid pre) (midSafe : unaffected sid mid) :
    let priorTrace := earlier ++ .registry sid (.adopt "write" h) :: pre
    let before := priorTrace ++ .publish sid row :: mid
    gate states t sid before during other d f live aborted = true →
      let rs := receipts (states h) (diskTrace h t (before ++ during))
      (rs.flatMap Receipt.rows)[(pending (states h)).length + (publications h t priorTrace).length]? = some row ∧
        ∃ r ∈ rs, row ∈ r.rows ∧ r.syscall "write" = .ok ∧ r.syscall "file-sync" = .ok ∧
          (r.materialized = false → r.syscall "link" = .ok ∧ r.syscall "session-dir-sync" = .ok) := by
  dsimp only
  intro entered
  let priorTrace := earlier ++ .registry sid (.adopt "write" h) :: pre
  have start : writer ((tableAfter t priorTrace) sid) = some h := by
    unfold priorTrace tableAfter
    rw [List.foldl_append,List.foldl_cons]
    exact (preserved _ sid pre preSafe).trans (by simp [advance,update,changeSlot,writer,Pure.jrAdopt])
  apply event_receipt states t sid row priorTrace mid during other d f live aborted h _ _ entered
  · rw [← last_route,flush_selects_event_writer]; exact start
  · rw [← last_route,flush_selects_event_writer]
    unfold tableAfter
    rw [List.foldl_append,List.foldl_cons]
    exact (preserved _ sid mid midSafe).trans start

theorem missing_writer_gate (states : Nat → State α) (t : Table) (sid : String)
    (before during : List (Event α)) (d f : Status)
    (missing : selected ((tableAfter t before) sid) = none) :
    gate states t sid before during [] d f true false = true := by
  rw [gate,missing]
  rfl

theorem failed_handle_stops (states : Nat → State α) (t : Table) (sid : String)
    (before during : List (Event α)) (other : List Status) (d : Status) (live aborted : Bool)
    (h : Nat) (bound : selected ((tableAfter t before) sid) = some h) :
    gate states t sid before during other d .failed live aborted = false := by
  cases passed : gate states t sid before during other d .failed live aborted with
  | false => rfl
  | true =>
    rw [gate,bound] at passed
    have ok := ((flush_succeeds ..).mp ((top_level_gate ..).mp passed).1).2 _ List.mem_cons_self
    simp only [finish,Status.thenDo] at ok
    split at ok <;> contradiction

/-- Embed the existing native approval protocol's publications and disk
    operations in one session's routed trace. A cut locates the flush lookup
    relative to the modeled writes and completions. -/
def onWriter (sid : String) (h : Nat) : DiskAction α → Event α
  | .publish row => .publish sid row
  | .beginWrite => .beginWrite h
  | .finishWrite m f => .finishWrite h m f

private theorem table_on_writer (t : Table) (sid : String) (h : Nat) (ops : List (DiskAction α)) :
    tableAfter t (ops.map (onWriter sid h)) = t := by
  induction ops with
  | nil => rfl
  | cons x xs ih => cases x <;> simpa [tableAfter,onWriter,advance] using ih

private theorem projection_on_writer (t : Table) (sid : String) (h : Nat) (ops : List (DiskAction α))
    (bound : writer (t sid) = some h) : diskTrace h t (ops.map (onWriter sid h)) = ops := by
  induction ops with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [diskTrace,onWriter,advance,forHandle,bound,ih]

open Lean ApprovalLog in
theorem approval_checkpoint (states : Nat → State Json) (t : Table) (sid : String) (h cut : Nat)
    (log : List Json) (between after : ApprovalCheckpoint.Script) (id : String) (c : Invocation)
    (q : Approval.Question) (st : Approval.Stages) (ta td : Json) (turn askOK decisionOK : Bool)
    (other : List Status) (d f : Status) (live aborted : Bool) :
    let ops := ApprovalCheckpoint.script log between after id c q st ta td turn askOK decisionOK
    let before := .registry sid (.adopt "write" h) :: (ops.take cut).map (onWriter sid h)
    let during := (ops.drop cut).map (onWriter sid h)
    (native log (ApprovalCheckpoint.published between) id c q st ta td turn askOK decisionOK).2 = true →
    gate states t sid before during other d f live aborted = true →
    let rs := receipts (states h) (diskTrace h t (before ++ during))
    rs.flatMap Receipt.rows = pending (states h) ++ [askedRow (nativeAsk id c) log.length ta] ++
      ApprovalCheckpoint.published between ++
      [decidedRow id "allowed-once" (log.length+1+(ApprovalCheckpoint.published between).length) td] ++
      ApprovalCheckpoint.published after ∧
      ∀ r ∈ rs, r.syscall "write" = .ok ∧ r.syscall "file-sync" = .ok ∧
        (r.materialized = false → r.syscall "link" = .ok ∧ r.syscall "session-dir-sync" = .ok) := by
  intro ops before during admitted passed
  let installed := update t sid (.adopt "write" h)
  have bound : writer (installed sid) = some h := by simp [installed,update,writer,changeSlot,Pure.jrAdopt]
  have atFlush : selected ((tableAfter t before) sid) = some h := by
    change selected ((tableAfter installed ((ops.take cut).map (onWriter sid h))) sid) = some h
    rw [table_on_writer,flush_selects_event_writer,bound]
  have traced : diskTrace h t (before ++ during) = ops := by
    change diskTrace h installed (((ops.take cut).map (onWriter sid h)) ++ ((ops.drop cut).map (onWriter sid h))) = ops
    rw [← List.map_append,List.take_append_drop,projection_on_writer _ _ _ _ bound]
  rw [gate,atFlush] at passed
  simp only [traced] at passed
  dsimp only
  rw [traced]
  apply ApprovalCheckpoint.approvals_synced_before_entry (states h) log between after id c q st ta td
    turn askOK decisionOK (.jsonl true d f :: other.map Listener.other) d f List.mem_cons_self live aborted
  exact Bool.and_eq_true_iff.mpr ⟨admitted,passed⟩

end HarnessSecurity.JournalRoute
