import PolicyCache
import Checkpoint
import «PolicyPersistenceProgram.types»

namespace HarnessSecurity.PolicyPersistence
open Pure PolicyCache

structure Header where
  format : Nat
  created : Nat
  cwd : Option String
  seeded : Bool
  cut : Nat
  deriving DecidableEq, Repr

structure Identity where
  format : Option Nat
  created : Nat
  cwd : Option String
  seeded : Option Bool
  cut : Option Nat
  deriving DecidableEq, Repr

def identity (h : Header) : Identity := ⟨some h.format,h.created,h.cwd,some h.seeded,some h.cut⟩

def matchesHeader (i : Identity) (h : Header) :=
  ppIdentity (ppFormat (i.format == some h.format)
    (ppLifecycle (i.created == h.created) (i.cwd == h.cwd) (i.seeded.getD false == h.seeded)))
    (i.cut.getD 0 == h.cut)

theorem match_iff (i : Identity) (h : Header) :
    matchesHeader i h = true ↔ i.format = some h.format ∧ i.created = h.created ∧
      i.cwd = h.cwd ∧ i.seeded.getD false = h.seeded ∧ i.cut.getD 0 = h.cut := by
  simp [matchesHeader,ppIdentity,ppFormat,ppLifecycle,and_assoc]

theorem own_identity (h : Header) : matchesHeader (identity h) h = true := by simp [match_iff,identity]

/-- One actively registered projection's row, produced before the first await in write.
    For the sandbox unit the state is null or an immutable mode string. -/
def snapshot (v : Int) (r : Read σ) : Option (Checkpoint σ) :=
  match r with
  | .gap _ => none
  | .ok c => some ⟨v,cursor c.count,some c.state⟩

structure Record (σ : Type) where
  slot : String
  owner : Identity
  row : Checkpoint σ

inductive Action | checkpoint | clean | flush | detach | put
  deriving DecidableEq, Repr

structure Write (σ : Type) where
  calls : List Action
  saved : Option (Record σ)

/-- Result of this write only. A failed put may leave an older table record.
    current is sampled once, after taking the projection cut. -/
def write (sid : String) (oid : Nat) (current : Option Nat) (h : Header)
    (rows : Option (Checkpoint σ)) (flushOK jsonOK putOK : Bool) : Write σ := Id.run do
  let some row := rows | return ⟨[.checkpoint],none⟩
  let active := ppAttached (current == some oid)
  let taken : List Action := [.checkpoint,.clean] ++ (if active then [.flush] else [])
  if active && !flushOK then return ⟨taken,none⟩
  let calls := taken ++ [.detach]
  if !h.seeded && h.cut != 0 then return ⟨taken,none⟩
  if !jsonOK then return ⟨calls,none⟩
  return ⟨calls ++ [.put], if putOK then some ⟨sid,identity h,row⟩ else none⟩

def lookup (record : Option (Record σ)) (sid : String) (h : Header) : Option (Checkpoint σ) := do
  let r ← record
  if r.slot == sid && matchesHeader r.owner h then some r.row else none

theorem lookup_evidence (r : Record σ) (sid : String) (h : Header) (row : Checkpoint σ)
    (hit : lookup (some r) sid h = some row) :
    r.slot = sid ∧ matchesHeader r.owner h = true ∧ row = r.row := by
  simpa [lookup, Bool.and_eq_true, eq_comm (a := row), ite_eq_iff,and_assoc] using hit

/-- Snapshot, flush (if still attached), lossless detachment, then storage. -/
theorem write_evidence (sid : String) (oid : Nat) (current : Option Nat) (h : Header)
    (rows : Option (Checkpoint σ)) (f j p : Bool) (r : Record σ)
    (saved : (write sid oid current h rows f j p).saved = some r) :
    rows = some r.row ∧ r.slot = sid ∧ r.owner = identity h ∧
      (current = some oid → f = true) ∧ j = true ∧ p = true ∧
      (write sid oid current h rows f j p).calls =
        [.checkpoint,.clean] ++ (if current = some oid then [.flush] else []) ++ [.detach,.put] := by
  cases rows <;> cases f <;> cases j <;> cases p <;>
    by_cases a : current = some oid <;> by_cases b : h.seeded = true <;> by_cases z : h.cut = 0 <;>
    simp_all [write,ppAttached] <;> subst_vars <;> simp_all

/-- Fresh prepared object (no current live cells). If a selected row fails,
    hydratePrepared retries with the full log and no rows. -/
def prepared (step : σ → α → σ) (s : σ) (v : Int) (record : Option (Record σ))
    (sid : String) (h : Header) (events : List (Row α)) : Cold σ :=
  match lookup record sid h with
  | none => restore step s v none 0 events
  | some row =>
    match restore step s v (some row) 0 events with
    | .ok n val => .ok n val
    | _ => restore step s v none 0 events

theorem rejected_row_refolds (step : σ → α → σ) (init : σ) (v : Int) (r : Record σ)
    (sid : String) (h : Header) (xs : List α) (reject : r.slot ≠ sid ∨ matchesHeader r.owner h = false) :
    prepared step init v (some r) sid h (numbered 0 xs) = .ok (cursor xs.length) (xs.foldl step init) := by
  rcases reject with key | life <;> simp [prepared, lookup, *, full_refold]

/-- A successful write from a coherent warm cell supplies the checkpoint premise
    of the restore theorem, even if other events arrive while flush is pending. -/
theorem written_reopens (step : σ → α → σ) (init : σ) (v : Int) (sid : String) (oid : Nat)
    (current : Option Nat) (h : Header) (a b later : List α) (f j p : Bool) (r : Record σ)
    (saved : (write sid oid current h
      (snapshot v (read step init (some ⟨a.length,a.foldl step init⟩) (numbered 0 (a++b)))) f j p).saved = some r) :
    prepared step init v (some r) sid h (numbered 0 ((a++b)++later)) =
      .ok (cursor ((a++b)++later).length) (((a++b)++later).foldl step init) := by
  obtain ⟨row,slot,owner,_⟩ := write_evidence _ _ _ _ _ _ _ _ _ saved
  rw [warm_read] at row
  have exactRow : r.row = ⟨v,cursor (a++b).length,some ((a++b).foldl step init)⟩ :=
    (Option.some.inj row).symm
  have replay := checkpoint_replay step init v [] (a++b) later
  simp only [List.nil_append,List.length_nil,Nat.zero_add,List.length_append] at replay
  have hit : lookup (some r) sid h = some r.row := by simp [lookup,slot,owner,own_identity]
  simp only [prepared,hit,exactRow,List.length_append,replay]

/-- The table slot either provides no usable identity, or its mode row came from
    a prefix of this very log. Time of write-back is intentionally unrestricted. -/
def Backed (step : σ → α → σ) (init : σ) (v : Int) (sid : String) (h : Header)
    (storedRecord : Option (Record σ)) (xs : List α) : Prop :=
  lookup storedRecord sid h = none ∨ ∃ pre tail, xs = pre++tail ∧
    lookup storedRecord sid h = some ⟨v,cursor pre.length,some (pre.foldl step init)⟩

theorem backed_append (step : σ → α → σ) (init : σ) (v : Int) (sid : String) (h : Header)
    (r : Option (Record σ)) (xs extra : List α) (source : Backed step init v sid h r xs) :
    Backed step init v sid h r (xs++extra) := by
  rcases source with miss | ⟨pre,tail,eq,hit⟩
  · exact .inl miss
  · exact .inr ⟨pre,tail++extra,by rw [eq,List.append_assoc],hit⟩

theorem live_supplies_prefix (step : σ → α → σ) (init : σ) (v : Int) (sid : String) (oid : Nat)
    (current : Option Nat) (h : Header) (a b later : List α) (f j p : Bool) (r : Record σ)
    (saved : (write sid oid current h (snapshot v (read step init
      (some ⟨a.length,a.foldl step init⟩) (numbered 0 (a++b)))) f j p).saved = some r) :
    Backed step init v sid h (some r) ((a++b)++later) := by
  obtain ⟨row,slot,owner,_⟩ := write_evidence _ _ _ _ _ _ _ _ _ saved
  rw [warm_read] at row
  refine .inr ⟨a++b,later,rfl,?_⟩
  simpa [lookup,slot,owner,own_identity,snapshot] using row.symm

/-- Successful coldSnapshot evaluates restore once and schedules the returned
    checkpoint. An error produces no write-back for that invocation. -/
def refreshRow (step : σ → α → σ) (init : σ) (v : Int) (sid : String) (h : Header)
    (storedRecord : Option (Record σ)) (xs : List (Row α)) : Option (Record σ) :=
  match restore step init v (lookup storedRecord sid h) 0 xs with
  | .ok n state => some ⟨sid,identity h,⟨v,n,some state⟩⟩
  | _ => none

theorem backed_restore (step : σ → α → σ) (init : σ) (v : Int) (sid : String) (h : Header)
    (storedRecord : Option (Record σ)) (xs : List α) (source : Backed step init v sid h storedRecord xs) :
    restore step init v (lookup storedRecord sid h) 0 (numbered 0 xs) = .ok (cursor xs.length) (xs.foldl step init) := by
  rcases source with miss | ⟨pre,tail,rfl,hit⟩
  · rw [miss,full_refold]
  · rw [hit]
    simpa only [List.nil_append,List.length_nil,Nat.zero_add,List.length_append]
      using checkpoint_replay step init v [] pre tail

theorem cold_refresh_supplies_prefix (step : σ → α → σ) (init : σ) (v : Int) (sid : String)
    (h : Header) (storedRecord : Option (Record σ)) (xs more : List α) (source : Backed step init v sid h storedRecord xs) :
    Backed step init v sid h (refreshRow step init v sid h storedRecord (numbered 0 xs)) (xs++more) := by
  refine .inr ⟨xs,more,rfl,?_⟩
  rw [refreshRow,backed_restore step init v sid h storedRecord xs source]
  simp [lookup,own_identity]

/-- Any finite sequence of completed cold write-backs may keep the older table
    value when storage fails. Each read observes its supplied cut of the log. -/
def refreshes (step : σ → α → σ) (init : σ) (v : Int) (sid : String) (h : Header)
    (storedRecord : Option (Record σ)) (xs : List α) : List (List α × Bool) → List α × Option (Record σ)
  | [] => (xs,storedRecord)
  | (tail,saved)::more =>
    let atCut := xs++tail
    let next := if saved then refreshRow step init v sid h storedRecord (numbered 0 atCut) else storedRecord
    refreshes step init v sid h next atCut more

theorem refresh_history (step : σ → α → σ) (init : σ) (v : Int) (sid : String) (h : Header)
    (r : Option (Record σ)) (xs : List α) (updates : List (List α × Bool))
    (source : Backed step init v sid h r xs) :
    let (ys,last) := refreshes step init v sid h r xs updates
    restore step init v (lookup last sid h) 0 (numbered 0 ys) = .ok (cursor ys.length) (ys.foldl step init) := by
  induction updates generalizing xs r with
  | nil => exact backed_restore step init v sid h r xs source
  | cons up next ih =>
    obtain ⟨tail,saved⟩ := up
    have extended := backed_append step init v sid h r xs tail source
    cases saved with
    | false => exact ih r (xs++tail) extended
    | true =>
      have fresh := cold_refresh_supplies_prefix step init v sid h r (xs++tail) [] extended
      exact ih _ _ (by simpa using fresh)


/-- With the attached object and its JSONL writer, a stored permission cut is
    backed by specific acknowledged rows. The writer may drain additional
    events after the projection snapshot. Without an owning listener a normal
    flush return alone cannot establish this theorem. -/
theorem attached_disk_reopen (v : Int) (sid : String) (oid : Nat) (h : Header)
    (a b : List E) (s : AuditQueue.State E) (ops : List (Checkpoint.DiskAction E))
    (ls : List Checkpoint.Listener) (d handle : Checkpoint.Status)
    (owner : Checkpoint.Listener.jsonl true d handle ∈ ls)
    (routed : AuditQueue.history s = a++b) (r : Record (Option String)) :
    let actions := ops.flatMap Checkpoint.lowerDisk
    let final := actions.foldl AuditQueue.step s
    let completion := Checkpoint.flush true final ls
    (write sid oid (some oid) h (snapshot v (read mode none
      (some ⟨a.length,a.foldl mode none⟩) (numbered 0 (a++b)))) (completion == .ok) true true).saved = some r →
    final.ack = (a++b) ++ actions.flatMap AuditQueue.emitted ∧
    (Checkpoint.receipts s ops).flatMap Checkpoint.Receipt.rows =
      AuditQueue.pending s ++ actions.flatMap AuditQueue.emitted ∧
    prepared mode none v (some r) sid h (numbered 0 final.ack) =
      .ok (cursor final.ack.length) (final.ack.foldl mode none) := by
  dsimp only
  intro saved
  have flushOK := (write_evidence _ _ _ _ _ _ _ _ _ saved).2.2.2.1 rfl
  have ok := beq_iff_eq.mp flushOK
  have good := ((Checkpoint.flush_succeeds ..).mp ok).2 _ owner
  obtain ⟨idle,empty⟩ := Checkpoint.empty_on_success _ _ _ good
  have drained := AuditQueue.successful_drain s (ops.flatMap Checkpoint.lowerDisk) idle empty
  have receipts := Checkpoint.ack_has_receipts s ops
  have content : (Checkpoint.receipts s ops).flatMap Checkpoint.Receipt.rows =
      AuditQueue.pending s ++ (ops.flatMap Checkpoint.lowerDisk).flatMap AuditQueue.emitted := by
    rw [receipts] at drained
    simpa [AuditQueue.history,List.append_assoc] using drained
  rw [routed] at drained
  refine ⟨drained,content,?_⟩
  rw [drained]
  exact written_reopens _ _ _ _ _ _ _ _ _ _ _ _ _ _ saved

/-- Hydration may visit an object that already advanced while a caller retained
    an older observation. The installed cell and the returned cut can differ. -/
def install (current : Option (Cell σ)) (row : Cell σ) :=
  match current with
  | none => row
  | some c => if ppKeep true (cursor c.count) (cursor row.count) then c else row

theorem newer_cell_retained (c r : Cell σ) (ahead : r.count < c.count) :
    install (some c) r = c := by simp [install,ppKeep,cursor]; omega

theorem at_or_behind_replaced (c r : Cell σ) (behind : c.count ≤ r.count) :
    install (some c) r = r := by simp [install,ppKeep,cursor]; omega

theorem reopened_command_mode (env : WebPermissionCommand.Environment) (req : WebPermissionCommand.Request)
    (sid : String) (oid : Nat) (h : Header) (m : String) (v : Int) (current : Option Nat)
    (pre tail : List E) (f j p : Bool) (r : Record (Option String))
    (committed : (oid, Presets.Event.sandbox m) ∈ (WebPermissionCommand.trace env req).edits)
    (noLater : ∀ x ∈ tail, escalationModeEvent x.tag = false)
    (saved : (write sid oid current h (snapshot v (read mode none
      (some ⟨pre.length,pre.foldl mode none⟩) (numbered 0 (pre++[modeRecord m])))) f j p).saved = some r)
    (sameSlot : sid = req.sid) :
    prepared mode none v (some r) req.sid h (numbered 0 (pre++[modeRecord m]++tail)) =
      .ok (cursor (pre++[modeRecord m]++tail).length) (some m) ∧
    (env.owner = true ∨ (env.available = true ∧ ∃ i,
      Remote.permittedAt (env.policy req) WebPermissionCommand.endpoint i (Remote.session req.sid))) := by
  subst sid
  have restored := written_reopens mode none v req.sid oid current h pre [modeRecord m] tail f j p r saved
  obtain ⟨standing,_,_,_,_,_,_,auth,_⟩ := command_standing env req oid m committed pre (modeRecord m::tail)
    pre tail rfl noLater
  rw [selected_replay] at standing
  simpa [List.append_assoc,standing] using And.intro restored auth

end HarnessSecurity.PolicyPersistence
