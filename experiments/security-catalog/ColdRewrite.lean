import JournalRetry
import LogScan
import ColdRewriteOrder
import «ColdRewriteProgram.types»

namespace HarnessSecurity.ColdRewrite
open LogScan

structure Handle (α : Type) where
  file : Bytes
  cursor : Nat
  cut : Option Nat
  pending : Option (List α)
  deriving BEq

def opened (file : Bytes) (r : Recovery α) : Handle α :=
  ⟨file,r.view.events.length,r.truncateTo,some r.recoveredTail⟩

inductive Result (α : Type) | ok (state : Handle α) | error (state : Handle α)
  deriving BEq

def bind (a b : Handle α → Result α) (s : Handle α) : Result α := match a s with
  | .ok t => b t
  | .error t => .error t

inductive Trim | ok | before | after
inductive Write | ok | shortWrite (n : Nat) | sync
structure Plan where
  trim : Trim := .ok
  replay : Write := .ok
  fresh : Write := .ok

def healthy : Plan := ⟨.ok,.ok,.ok⟩

def asBytes (xs : Bytes) : ByteArray := ⟨xs.toArray⟩
def schedule : Write → JournalIO.Schedule
  | .ok => JournalRetry.faults []
  | .shortWrite n => JournalRetry.faults [.write] n
  | .sync => JournalRetry.faults [.syncAppend]

/-- The two error cases use an append whose rollback returned successfully. -/
def written (w : Write) (file body : Bytes) : Bool × Bytes := match w with
  | .ok => (true,file ++ body)
  | _ => (false,file)

theorem written_exact (w : Write) (file body : Bytes) (cursor count : Nat) (h : count ≠ 0) :
    let r := JournalRetry.attempt (schedule w) ⟨asBytes file,cursor⟩ (asBytes body) count
    (r.errors.isEmpty,r.file.contents.data.toList) = written w file body := by
  cases w <;> simp [schedule,JournalRetry.success,JournalRetry.write_restored,
    JournalRetry.sync_restored,h,written,asBytes]

def trim (op : Trim) (s : Handle α) : Result α := match s.cut with
  | none => .ok s
  | some n =>
    let t := {s with file := s.file.take n}
    match op with
    | .ok => .ok {t with cut := none}
    | .before => .error s
    | .after => .error t

def replay (encode : List α → Bytes) (w : Write) (s : Handle α) : Result α :=
  match s.pending with
  | none => .ok s
  | some rows =>
    if Pure.coldRewritePending rows.length then
      let (ok, file) := written w s.file (encode rows)
      if ok then .ok {s with file, pending := none} else .error {s with file}
    else .ok {s with pending := none}

def fresh (encode : List α → Bytes) (w : Write) (rows : List α) (s : Handle α) : Result α :=
  let (ok,file) := written w s.file (encode rows)
  if ok then .ok {s with file,cursor := (Pure.afterJournalAppend s.cursor rows.length).toNat}
  else .error {s with file}

def run (encode : List α → Bytes) (p : Plan) (s : Handle α) (rows : List α) :=
  if Pure.coldSkipAppend rows.length then Result.ok s else
    order bind (trim p.trim) (replay encode p.replay) (fresh encode p.fresh rows) s

def retained (s : Handle α) := s.cut.elim s.file (fun n => s.file.take n)

def tailBytes (encode : List α → Bytes) : Option (List α) → Bytes
  | some (x :: xs) => encode (x :: xs)
  | _ => []

def complete (encode : List α → Bytes) (s : Handle α) (rows : List α) : Handle α :=
  ⟨retained s ++ tailBytes encode s.pending ++ encode rows,s.cursor + rows.length,none,none⟩

theorem empty_append (encode : List α → Bytes) (p : Plan) (s : Handle α) :
    run encode p s [] = .ok s := rfl

private theorem trim_exact (enc : List α → Bytes) (p : Trim) (s : Handle α) (rows : List α) :
    match trim p s with
    | .error t => complete enc t rows = complete enc s rows
    | .ok t => complete enc t rows = complete enc s rows ∧ t.cut = none := by
  cases s with
  | mk file cursor cut pending =>
    cases cut <;> cases p <;> simp [trim,complete,retained,Option.elim,List.take_take]

private theorem replay_exact (enc : List α → Bytes) (p : Write) (s : Handle α) (rows : List α)
    (clean : s.cut = none) :
    match replay enc p s with
    | .error t => complete enc t rows = complete enc s rows
    | .ok t => complete enc t rows = complete enc s rows ∧ t.cut = none ∧ t.pending = none := by
  cases s with
  | mk file cursor cut pending =>
    cases clean
    cases pending with
    | none => simp [replay]
    | some xs =>
      cases xs <;> cases p <;>
        simp [replay,complete,retained,tailBytes,written,Pure.coldRewritePending,Option.elim]

private theorem advance (n k : Nat) : (Pure.afterJournalAppend n k).toNat = n + k := by
  unfold Pure.afterJournalAppend
  omega

theorem attempt_exact (enc : List α → Bytes) (p : Plan) (s : Handle α) (x : α) (xs : List α) :
    match run enc p s (x :: xs) with
    | .ok t => t = complete enc s (x :: xs)
    | .error t => complete enc t (x :: xs) = complete enc s (x :: xs) := by
  have skip : Pure.coldSkipAppend (x::xs).length = false := by
    simp [Pure.coldSkipAppend]
    omega
  simp only [run,skip,Bool.false_eq_true,ite_false,order,bind]
  have tr := trim_exact enc p.trim s (x::xs)
  cases ht : trim p.trim s with
  | error t => simpa only [ht] using tr
  | ok t =>
    rw [ht] at tr
    simp only []
    have rr := replay_exact enc p.replay t (x::xs) tr.2
    cases hr : replay enc p.replay t with
    | error u =>
      rw [hr] at rr
      exact rr.trans tr.1
    | ok u =>
      rw [hr] at rr
      have eq := rr.1.trans tr.1
      rw [← eq]
      have cursor := advance u.cursor (x::xs).length
      cases p.fresh <;> simp [fresh,written,complete,retained,tailBytes,rr.2.1,rr.2.2,Option.elim] at cursor ⊢
      exact cursor

def accepts (seq : α → Nat) (cursor index : Nat) : List α → Bool
  | [] => true
  | x :: xs => !Pure.coldBadSeq (seq x) cursor index && accepts seq cursor (index+1) xs

def checkedRun (seq : α → Nat) (enc : List α → Bytes) (p : Plan) (s : Handle α) (rows : List α) :=
  if accepts seq s.cursor 0 rows then run enc p s rows else Result.error s

theorem accepted_seq (seq : α → Nat) (cursor index : Nat) (rows : List α)
    (good : accepts seq cursor index rows = true) (i : Nat) (row : α)
    (found : rows[i]? = some row) : seq row = cursor + index + i := by
  induction rows generalizing index i with
  | nil => simp at found
  | cons head rest ih =>
    simp only [accepts,Bool.and_eq_true,Bool.not_eq_true'] at good
    cases i with
    | zero =>
      simp at found
      subst row
      have item := good.1
      simp [Pure.coldBadSeq] at item
      omega
    | succ i =>
      have item := ih (index+1) good.2 i (by simpa using found)
      omega

/-- Resubmit a batch on the same live handle after a rejected attempt. -/
def checkedTries (seq : α → Nat) (enc : List α → Bytes) (rows : List α) (s : Handle α) :
    List Plan → Option (Handle α)
  | [] => none
  | p :: ps => match checkedRun seq enc p s rows with
    | .ok t => some t
    | .error t => checkedTries seq enc rows t ps

theorem checked_retry_exact (seq : α → Nat) (enc : List α → Bytes) (x : α) (xs : List α)
    (s t : Handle α) (plans : List Plan)
    (done : checkedTries seq enc (x::xs) s plans = some t) :
    accepts seq s.cursor 0 (x::xs) = true ∧ t = complete enc s (x::xs) := by
  induction plans generalizing s with
  | nil => simp [checkedTries] at done
  | cons p ps ih =>
    cases gate : accepts seq s.cursor 0 (x::xs) with
    | false =>
      have tail := ih s (by simpa [checkedTries,checkedRun,gate] using done)
      simp [gate] at tail
    | true =>
      refine ⟨rfl,?_⟩
      have step := attempt_exact enc p s x xs
      cases h : run enc p s (x::xs) with
      | ok u =>
        have found : u = t := by simpa [checkedTries,checkedRun,gate,h] using done
        simpa only [h,found] using step
      | error u =>
        rw [h] at step
        exact (ih u (by simpa [checkedTries,checkedRun,gate,h] using done)).2.trans step

private theorem trim_ok (s : Handle α) :
    trim .ok s = .ok {s with file := retained s,cut := none} := by
  cases s with
  | mk file cursor cut pending => cases cut <;> rfl

private theorem replay_ok (enc : List α → Bytes) (s : Handle α) :
    replay enc .ok s = .ok {s with file := s.file ++ tailBytes enc s.pending,pending := none} := by
  cases s with
  | mk file cursor cut pending =>
    cases pending with
    | none => simp [replay,tailBytes]
    | some rows => cases rows <;> simp [replay,tailBytes,written,Pure.coldRewritePending]

theorem ready_commit (enc : List α → Bytes) (s : Handle α) (x : α) (xs : List α) :
    run enc healthy s (x::xs) = .ok (complete enc s (x::xs)) := by
  have skip : Pure.coldSkipAppend (x::xs).length = false := by simp [Pure.coldSkipAppend]; omega
  simp only [run,skip,Bool.false_eq_true,ite_false,healthy,order,bind,trim_ok,replay_ok,fresh,written,
    ite_true,advance,complete]

/-- A valid batch retried on this same handle eventually commits once a
fault-free attempt is available, including after an effective but unacknowledged truncate. -/
theorem eventually_commit (seq : α → Nat) (enc : List α → Bytes) (s : Handle α) (x : α) (xs : List α)
    (ps : List Plan) (good : accepts seq s.cursor 0 (x::xs) = true) :
    checkedTries seq enc (x::xs) s (ps ++ [healthy]) = some (complete enc s (x::xs)) := by
  induction ps generalizing s with
  | nil => simp [checkedTries,checkedRun,good,ready_commit]
  | cons p rest ih =>
    have step := attempt_exact enc p s x xs
    cases h : run enc p s (x::xs) with
    | ok t =>
      rw [h] at step
      simpa only [List.cons_append,checkedTries,checkedRun,good,ite_true,h,Option.some.injEq] using step
    | error t =>
      rw [h] at step
      have cursor : t.cursor = s.cursor := by
        have eq := congrArg Handle.cursor step
        simpa [complete] using eq
      simp only [List.cons_append,checkedTries,checkedRun,good,ite_true,h]
      rw [ih t (by simpa only [cursor] using good),step]

end HarnessSecurity.ColdRewrite
