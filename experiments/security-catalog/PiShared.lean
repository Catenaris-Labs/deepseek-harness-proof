import PiSharedPredicates
import CredentialList

namespace HarnessSecurity.PiShared

open CredentialListIR (Rows Observation Host piStored)

structure Control where
  active : Option Nat := none
  nextOp : Nat := 0
  nextTicket : Nat := 0
  /-- A separate identity per attached reader, including readers of retired operations. -/
  readers : List (Nat × Nat) := []
  deriving BEq, Repr

structure Request where
  file : Bool
  revision : Option String
  signal : Bool
  preAbort : Option String
  deriving Repr

inductive Route where
  | rejected (reason : String)
  | cached
  | single (op : Nat)
  | shared (op ticket : Nat) (created : Bool)
  deriving BEq, Repr

def admit (c : Control) (cachedRevision : Option String) (r : Request) : Control × Route := Id.run do
  if r.signal then
    if let some reason := r.preAbort then return (c,.rejected reason)
  if Predicates.direct r.file then return ({c with nextOp := c.nextOp + 1}, .single c.nextOp)
  if Predicates.hit r.revision.isSome (r.revision == cachedRevision) then return (c,.cached)
  let create := Predicates.start c.active.isSome
  let id := c.active.getD c.nextOp
  return (⟨some id, if create then c.nextOp + 1 else c.nextOp, c.nextTicket + 1,
      (c.nextTicket,id)::c.readers⟩, .shared id c.nextTicket create)

theorem join_existing (c : Control) (id : Nat) (cached observed : Option String) (signal : Bool)
    (own : c.active = some id) (miss : Predicates.hit observed.isSome (observed == cached) = false) :
    admit c cached ⟨true,observed,signal,none⟩ =
      (⟨some id,c.nextOp,c.nextTicket+1,(c.nextTicket,id)::c.readers⟩,.shared id c.nextTicket false) := by
  cases signal <;> simp [admit, Predicates.direct, miss, own, Predicates.start, Projection.Expr.eval]

theorem fresh_if_idle (c : Control) (cached observed : Option String) (signal : Bool)
    (idle : c.active = none) (miss : Predicates.hit observed.isSome (observed == cached) = false) :
    admit c cached ⟨true,observed,signal,none⟩ =
      (⟨some c.nextOp,c.nextOp+1,c.nextTicket+1,(c.nextTicket,c.nextOp)::c.readers⟩,
       .shared c.nextOp c.nextTicket true) := by
  cases signal <;> simp [admit, Predicates.direct, miss, idle, Predicates.start, Projection.Expr.eval]

/-- Both promise callbacks compare the captured reload object with the slot. -/
def settle (c : Control) (id : Nat) (success : Bool) : Control :=
  let same := c.active == some id
  if (if success then Predicates.afterSuccess same else Predicates.afterFailure same)
  then {c with active := none} else c

def remaining (c : Control) (ticket : Nat) := c.readers.eraseP fun p => p.1 == ticket

/-- Leaving removes exactly the captured ticket. A detached operation may
    still have live readers even after its promise clears the current slot. -/
def leave (c : Control) (ticket : Nat) : Control × Option Nat :=
  match c.readers.lookup ticket with
  | none => (c,none)
  | some id =>
    let rest := remaining c ticket
    let stop := Predicates.stop (!(rest.any fun p => p.2 == id)) (c.active == some id)
    ( {c with readers := rest, active := if stop then none else c.active},
      if stop then some id else none )

theorem cancel_iff (c : Control) (ticket id : Nat) :
    (leave c ticket).2 = some id ↔ c.readers.lookup ticket = some id ∧
      c.active = some id ∧ ∀ p ∈ remaining c ticket, p.2 ≠ id := by
  cases found : c.readers.lookup ticket with
  | none => simp [leave, found]
  | some op =>
    by_cases same : c.active = some op
    · by_cases live : ∃ p ∈ remaining c ticket, p.2 = op
      · have any : (remaining c ticket).any (fun p => p.2 == op) = true := by simpa using live
        simp [leave, found, same, Predicates.stop, Projection.Expr.eval, any]
        grind
      · have no : (remaining c ticket).any (fun p => p.2 == op) = false := by
          cases h : (remaining c ticket).any (fun p => p.2 == op) with
          | false => rfl
          | true => exact False.elim (live (by simpa using h))
        simp [leave, found, same, Predicates.stop, Projection.Expr.eval, no]
        grind
    · have diff : (c.active == some op) = false := beq_eq_false_iff_ne.mpr same
      simp [leave, found, Predicates.stop, Projection.Expr.eval, diff]
      grind

def readerCount (c : Control) (id : Nat) := c.readers.countP (fun p => p.2 == id)

private theorem erase_one (rs : List (Nat × Nat)) (ticket id op : Nat) (found : rs.lookup ticket = some id) :
    rs.countP (fun p => p.2 == op) =
      (rs.eraseP (fun p => p.1 == ticket)).countP (fun p => p.2 == op) + (if id = op then 1 else 0) := by
  induction rs with
  | nil => cases found
  | cons row xs ih =>
    obtain ⟨t,i⟩ := row
    by_cases same : t = ticket
    · subst t
      have k : i = id := by simpa [List.lookup] using found
      subst i
      simp [List.countP_cons]
    · have no : (ticket == t) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
      have tail : xs.lookup ticket = some id := by simpa only [List.lookup,no] using found
      rw [List.eraseP_cons_of_neg (by simpa using same), List.countP_cons, List.countP_cons]
      have count := ih tail
      omega

theorem leave_count (c : Control) (ticket id op : Nat) (found : c.readers.lookup ticket = some id) :
    readerCount c op = readerCount (leave c ticket).1 op + (if id = op then 1 else 0) := by
  simpa [readerCount,leave,found,remaining] using erase_one c.readers ticket id op found

theorem stale_settlement (c : Control) (old : Nat) (success : Bool) (stale : c.active ≠ some old) :
    settle c old success = c := by
  have diff := beq_eq_false_iff_ne.mpr stale
  cases success <;> simp [settle, diff, Predicates.afterSuccess, Predicates.afterFailure, Projection.Expr.eval]

theorem settled_slot (c : Control) (id : Nat) (success : Bool) (own : c.active = some id) :
    (settle c id success).active = none ∧ (settle c id success).readers = c.readers := by
  cases success <;> simp [settle, own, Predicates.afterSuccess, Predicates.afterFailure, Projection.Expr.eval]

structure Cache (α : Type) where
  data : α
  revision : Option String

/-- Publication happens inside the lock callback, before the backend promise
    settles. A backend can still reject after this assignment. -/
def publish (_ : Cache α) (data : α) (observedRevision : Option String) : Cache α :=
  ⟨data, observedRevision⟩

inductive Content (α : Type) where
  | empty | parsed (data : α) | invalid (message : String)

/-- Empty and missing content both parse to an empty object. A decode failure
    exits before updateReadState. Revision is sampled inside the callback. -/
def locked (initial : Cache α) (empty : α) (file : Bool) (rev : Option String) (content : Content α) :
    Cache α × Except String α :=
  let observed := if file then rev else none
  match content with
  | .empty => (publish initial empty observed, .ok empty)
  | .parsed data => (publish initial data observed, .ok data)
  | .invalid msg => (initial, .error msg)

def Cache.map (f : α → β) (c : Cache α) : Cache β := ⟨f c.data,c.revision⟩
def Content.map (f : α → β) : Content α → Content β
  | .empty => .empty | .parsed data => .parsed (f data) | .invalid msg => .invalid msg

theorem locked_map (f : α → β) (c : Cache α) (empty : α) (file : Bool) (rev : Option String) (content : Content α) :
    locked (c.map f) (f empty) file rev (content.map f) =
      ((locked c empty file rev content).1.map f, (locked c empty file rev content).2.map f) := by
  cases content <;> rfl

def publications (c : Cache α) (empty : α) (file : Bool) : List (Option String × Content α) → Cache α
  | [] => c
  | (rev,content)::rest => publications (locked c empty file rev content).1 empty file rest

theorem publications_map (f : α → β) (c : Cache α) (empty : α) (file : Bool)
    (steps : List (Option String × Content α)) :
    publications (c.map f) (f empty) file (steps.map fun (rev,v) => (rev,v.map f)) =
      (publications c empty file steps).map f := by
  induction steps generalizing c with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨rev,v⟩ := row
    simp only [List.map_cons,publications,locked_map,ih]

inductive Action (α : Type) where
  | openRead (request : Request) | callback (file : Bool) (revision : Option String) (content : Content α)
  | settled (id : Nat) (success : Bool) | finallyLeave (ticket : Nat)

def Action.map (f : α → β) : Action α → Action β
  | .openRead r => .openRead r | .callback file rev v => .callback file rev (v.map f)
  | .settled id ok => .settled id ok | .finallyLeave t => .finallyLeave t

structure Frame (α : Type) where
  control : Control
  cache : Cache α
  admission : Option Route := none
  aborted : Option Nat := none

def Frame.map (f : α → β) (s : Frame α) : Frame β := ⟨s.control,s.cache.map f,s.admission,s.aborted⟩

def advance (empty : α) (s : Frame α) : Action α → Frame α
  | .openRead req =>
    let (ctrl,route) := admit s.control s.cache.revision req
    ⟨ctrl,s.cache,some route,none⟩
  | .callback file rev v => ⟨s.control,(locked s.cache empty file rev v).1,none,none⟩
  | .settled id ok => ⟨settle s.control id ok,s.cache,none,none⟩
  | .finallyLeave t =>
    let (ctrl,aborted) := leave s.control t
    ⟨ctrl,s.cache,none,aborted⟩

def frames (empty : α) (s : Frame α) : List (Action α) → List (Frame α)
  | [] => []
  | event::rest =>
    let next := advance empty s event
    next :: frames empty next rest

/-- Preserve every admission, abort, reader table and revision across any
    finite scheduling of reads, backend callbacks, settlements and departures. -/
theorem frames_map (f : α → β) (empty : α) (s : Frame α) (events : List (Action α)) :
    frames (f empty) (s.map f) (events.map (Action.map f)) = (frames empty s events).map (Frame.map f) := by
  have step (s : Frame α) (e : Action α) :
      advance (f empty) (s.map f) (e.map f) = (advance empty s e).map f := by
    cases e with
    | callback file rev v => simp [Action.map, advance, Frame.map, locked_map]
    | _ => rfl
  induction events generalizing s with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons,frames,step,ih]

inductive Winner (α : Type) where
  | returned (data : α)
  | failed (message : String)

def Winner.map (f : α → β) : Winner α → Winner β
  | .returned data => .returned (f data)
  | .failed reason => .failed reason

/-- The winning outcome belongs to the captured operation. For a shared call
    with a signal, that outcome can also come from the caller's abort race. -/
def fallbackOn (route : Route) (signal : Bool) : Bool :=
  match route with
  | .single _ => Predicates.directFallback signal
  | .shared .. => Predicates.fileFallback signal
  | _ => false

def answer (route : Route) (signal : Bool) (entryCache catchCache : α) (result : Nat → Winner α) :
    Except String α := match route with
  | .cached => .ok entryCache
  | .rejected err => .error err
  | .single id | .shared id _ _ => match result id with
    | .returned data => .ok data
    | .failed err => if fallbackOn route signal then .ok catchCache else .error err

theorem answer_map (f : α → β) (route : Route) (signal : Bool) (entry fallback : α) (result : Nat → Winner α) :
    answer route signal (f entry) (f fallback) (fun i => (result i).map f) =
      (answer route signal entry fallback result).map f := by
  cases route with
  | rejected | cached => rfl
  | single id | shared id _ _ => cases h : result id <;> cases signal <;> simp [answer, Winner.map, h, Except.map] <;> rfl

theorem failure_source (id ticket : Nat) (created signal : Bool) (entry fallback : α) (result : Nat → Winner α)
    (h : result id = .failed message) :
    answer (.shared id ticket created) signal entry fallback result =
      (if signal then .error message else .ok fallback) := by cases signal <;> simp [answer,h,fallbackOn,Predicates.fileFallback]

def listed (rows : α → Rows) (route : Route) (signal : Bool) (entry fallback : α)
    (winners : Nat → Winner α) (postAbort : Option String) : Observation :=
  let loaded := (answer route signal entry fallback winners).map rows
  let host : Host := ⟨fun _ => loaded, Except.ok, signal⟩
  piStored.observe host (fun _ _ => "") [postAbort]

/-- Projection to public metadata commutes with a cache hit, fresh reload,
    join, abort and fallback. The outer list's final signal check still runs. -/
theorem listed_private (rows : α → Rows) (c : Control) (r : Request) (revision : Option String)
    (entryA entryB fallbackA fallbackB : α) (a b : Nat → Winner α) (post : Option String)
    (entry : rows entryA = rows entryB) (fallback : rows fallbackA = rows fallbackB)
    (publicResults : ∀ i, (a i).map rows = (b i).map rows) :
    listed rows (admit c revision r).2 r.signal entryA fallbackA a post =
    listed rows (admit c revision r).2 r.signal entryB fallbackB b post := by
  unfold listed
  simp only [← answer_map, entry, fallback, publicResults]

structure Record (α : Type) where
  provider : String
  kind : String
  privateData : α

abbrev Store (α : Type) := List (Record α)
def metadata (s : Store α) : Rows := s.map fun r => (r.provider,r.kind)
def replace (edit : String → α → β) (s : Store α) : Store β :=
  s.map fun r => ⟨r.provider,r.kind,edit r.provider r.privateData⟩

@[simp] theorem metadata_replace (edit : String → α → β) (s : Store α) :
    metadata (replace edit s) = metadata s := by simp [metadata,replace,List.map_map]

abbrev Writes (α : Type) := List (Option String × Content (Store α))
def editWrites (f : String → α → β) (w : Writes α) : Writes β :=
  w.map fun (rev,v) => (rev,v.map (replace f))

/-- Two ordered callback histories, before admission and between admission
    and rejection handling. An intervening successful callback can replace
    the fallback, including one on an operation whose backend later rejects. -/
def fromHistory (c : Control) (r : Request) (initial : Cache (Store α)) (before during : Writes α)
    (winners : Nat → Winner (Store α)) (post : Option String) : Observation :=
  let entry := publications initial [] r.file before
  let fallback := publications entry [] r.file during
  listed metadata (admit c entry.revision r).2 r.signal entry.data fallback.data winners post

theorem history_private (edit : String → α → β) (c : Control) (r : Request)
    (initial : Cache (Store α)) (before during : Writes α) (winners : Nat → Winner (Store α)) (post : Option String) :
    fromHistory c r (initial.map (replace edit)) (editWrites edit before) (editWrites edit during)
      (fun i => (winners i).map (replace edit)) post = fromHistory c r initial before during winners post := by
  have mapped (s : Cache (Store α)) (w : Writes α) :
      publications (s.map (replace edit)) [] r.file (editWrites edit w) =
        (publications s [] r.file w).map (replace edit) := publications_map (replace edit) s [] r.file w
  simp only [fromHistory, mapped]
  unfold listed
  simp only [← answer_map, Cache.map, metadata_replace]
  have win : (fun i => ((winners i).map (replace edit)).map metadata) =
      (fun i => (winners i).map metadata) := by
    funext i
    cases h : winners i <;> simp [Winner.map]
  rw [win]

end HarnessSecurity.PiShared
