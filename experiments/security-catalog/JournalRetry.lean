import JournalRetryFlow
import «JournalCursorProgram.types»
import SearchJournal
import AuditQueue

namespace HarnessSecurity.JournalRetry
open JournalIO SearchCredentialResult

structure File where
  contents : ByteArray
  cursor : Nat
  deriving BEq

structure Result where
  file : File
  errors : List Op
  calls : List Op
  deriving BEq

def attempt (p : Schedule) (file : File) (body : ByteArray) (count : Nat) : Result :=
  if count = 0 then ⟨file, [], []⟩ else
  let io := append (invoke p body) {}
  let cursor := if io.errors.isEmpty then (Pure.afterJournalAppend file.cursor count).toNat else file.cursor
  ⟨⟨⟨file.contents.data ++ io.suffix.data⟩,cursor⟩, io.errors, io.calls⟩

def faults (ops : List Op) (written : Nat := 0) (truncated : Bool := false) : Schedule :=
  ⟨fun op => ops.contains op, written, truncated⟩

/-- A rejected write can leave any number of the offered bytes. When close,
truncate, sync and cleanup succeed, the exception reports the original write
failure, and the file and cursor are exactly as they were before the attempt. -/
theorem write_restored (file : File) (body : ByteArray) (count written : Nat) (h : count ≠ 0) :
    attempt (faults [.write] written) file body count =
    ⟨file,[.write],[.encode,.openAppend,.stat,.write,.closeAppend,
      .openRepair,.truncate,.syncRepair,.closeRepair]⟩ := by
  have io : append (invoke (faults [.write] written) body) {} =
      ⟨ByteArray.empty,true,[.write],[.encode,.openAppend,.stat,.write,.closeAppend,.openRepair,.truncate,.syncRepair,.closeRepair]⟩ := rfl
  cases file with
  | mk contents cursor =>
    cases contents
    simp [attempt,h,io]

theorem sync_restored (file : File) (body : ByteArray) (count : Nat) (h : count ≠ 0) :
    attempt (faults [.syncAppend]) file body count =
    ⟨file,[.syncAppend],[.encode,.openAppend,.stat,.write,.syncAppend,.closeAppend,
      .openRepair,.truncate,.syncRepair,.closeRepair]⟩ := by
  have io : append (invoke (faults [.syncAppend]) body) {} =
      ⟨ByteArray.empty,true,[.syncAppend],[.encode,.openAppend,.stat,.write,.syncAppend,.closeAppend,.openRepair,.truncate,.syncRepair,.closeRepair]⟩ := rfl
  cases file with
  | mk contents cursor =>
    cases contents
    simp [attempt,h,io]

theorem success (file : File) (body : ByteArray) (count : Nat) (h : count ≠ 0) :
    attempt (faults []) file body count =
    ⟨⟨⟨file.contents.data ++ body.data⟩, file.cursor + count⟩,[],
      [.encode,.openAppend,.stat,.write,.syncAppend,.closeAppend]⟩ := by
  have io : append (invoke (faults []) body) {} =
      ⟨body,true,[],[.encode,.openAppend,.stat,.write,.syncAppend,.closeAppend]⟩ := rfl
  simp [attempt,h,io,Pure.afterJournalAppend]
  omega

inductive Interruption | write (written : Nat) | sync

def retryStep (body : ByteArray) (count : Nat) (file : File) : Interruption → File
  | .write n => (attempt (faults [.write] n) file body count).file
  | .sync => (attempt (faults [.syncAppend]) file body count).file

/-- For an already materialized file and a fixed nonempty validated batch,
any finite sequence of recoverable errors followed by success appends exactly
one copy and advances the writer exactly once. -/
theorem retries_commit_once (file : File) (body : ByteArray) (count : Nat) (h : count ≠ 0)
    (interruptions : List Interruption) :
    (attempt (faults []) (interruptions.foldl (retryStep body count) file) body count).file =
      ⟨⟨file.contents.data ++ body.data⟩, file.cursor + count⟩ := by
  induction interruptions with
  | nil => rw [List.foldl_nil,success _ _ _ h]
  | cons i rest ih =>
    cases i <;> simpa only [List.foldl_cons,retryStep,write_restored _ _ _ _ h,sync_restored _ _ _ h] using ih

/-- One chained drain turn. New rows arrive after the buffer splice and before
the persistence promise settles. The next turn is free to encode a larger batch. -/
structure Drain (α : Type) where
  file : File
  buffered : List α
  deriving BEq

def drainTurn (encode : List α → ByteArray) (p : Schedule) (d : Drain α) (arrivals : List α) : Drain α :=
  let result := attempt p d.file (encode d.buffered) d.buffered.length
  let queue : AuditQueue.State α := {flight := some d.buffered, buffered := arrivals}
  let action := if result.errors.isEmpty then AuditQueue.Action.persisted else .writeFailed
  ⟨result.file,(AuditQueue.step queue action).buffered⟩

def interruptionSchedule : Interruption → Schedule
  | .write n => faults [.write] n
  | .sync => faults [.syncAppend]

theorem interrupted_turn (encode : List α → ByteArray) (file : File) (first : α) (rest arrivals : List α)
    (i : Interruption) :
    drainTurn encode (interruptionSchedule i) ⟨file, first :: rest⟩ arrivals =
      ⟨file,(first :: rest) ++ arrivals⟩ := by
  cases i <;> simp [drainTurn,interruptionSchedule,write_restored,sync_restored,AuditQueue.step]

/-- After any finite number of recoverable failures, including arrivals while
each failed write is in flight, the eventual successful drain contains the
original rows followed by every arrival, in order, in exactly one payload. -/
theorem drain_retries_in_order (encode : List α → ByteArray) (file : File) (first : α) (rest : List α)
    (rounds : List (Interruption × List α)) :
    let rows := (first :: rest) ++ rounds.flatMap Prod.snd
    let pending := rounds.foldl (fun d r => drainTurn encode (interruptionSchedule r.1) d r.2)
      ⟨file,first :: rest⟩
    drainTurn encode (faults []) pending [] =
      ⟨⟨⟨file.contents.data ++ (encode rows).data⟩,file.cursor + rows.length⟩,[]⟩ := by
  induction rounds generalizing rest with
  | nil => simp [drainTurn,success,AuditQueue.step]
  | cons r rs ih =>
    simp only [List.foldl_cons,interrupted_turn,List.flatMap_cons,List.cons_append]
    simpa only [List.cons_append,List.append_assoc] using ih (rest ++ r.2)

structure Batch where
  schedule : Schedule
  slots : List SearchJournal.Slot

def searchAttempt (compress : ByteArray → ByteArray) (mode : String) (s : Nat → Secrets)
    (file : File) (b : Batch) : Result :=
  let rows := SearchJournal.lines s file.cursor b.slots
  attempt b.schedule file (SearchJournal.bytes compress mode .append rows) rows.length

def history (compress : ByteArray → ByteArray) (mode : String) (s : Nat → Secrets)
    (file : File) : List Batch → List Result
  | [] => []
  | b :: rest =>
    let result := searchAttempt compress mode s file b
    result :: history compress mode s result.file rest

/-- Observations include every intermediate file, cursor, error operation and
ordered I/O call. Both executions see the same fault and partial-write schedule. -/
theorem search_history_private (compress : ByteArray → ByteArray) (mode : String)
    (s t : Nat → Secrets) (file : File) (batches : List Batch)
    (same : ∀ b ∈ batches, ∀ x, SearchJournal.Slot.search x ∈ b.slots →
      lookupStatus x.ctx (s x.index) = lookupStatus x.ctx (t x.index)) :
    history compress mode s file batches = history compress mode t file batches := by
  induction batches generalizing file with
  | nil => rfl
  | cons b rest ih =>
    have rows := SearchJournal.batch_private s t file.cursor b.slots (same b (by simp))
    have step : searchAttempt compress mode s file b = searchAttempt compress mode t file b := by
      simp only [searchAttempt,rows]
    simp only [history,step]
    rw [ih _ (fun c hc => same c (by simp [hc]))]

theorem search_history_raw (compress : ByteArray → ByteArray) (mode : String)
    (s t : Nat → Secrets) (file : File) (batches : List Batch)
    (valid : ∀ b ∈ batches, ∀ x, SearchJournal.Slot.search x ∈ b.slots →
      ∀ side ∈ [s x.index, t x.index],
      let ref := x.ctx.options.reference
      side.error ref = none ∧ ∃ src raw key, KeyAuthorization.selected side.sources ref = some (src,raw) ∧
        KeyAuthorization.normalize raw = .ok key) :
    history compress mode s file batches = history compress mode t file batches := by
  apply search_history_private
  intro b mem x slot
  have good := valid b mem x slot
  exact ((KeyAuthorization.usable_iff ..).2 (good (s x.index) (by simp))).trans
    ((KeyAuthorization.usable_iff ..).2 (good (t x.index) (by simp))).symm

end HarnessSecurity.JournalRetry
