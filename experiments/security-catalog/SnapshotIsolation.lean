import StockToolFields
import «SnapshotProgram.types»

namespace HarnessSecurity.SnapshotIsolation

/-- Primitive labels distinguish null, booleans, strings and accepted finite
    numbers. Host object identities have a single address space. -/
inductive Value | atom (label : String) | ref (address : Nat) deriving DecidableEq, BEq, Repr
structure Row where
  kind : String
  field : String → Option Value
  keys : List String := []

def Row.write (row : Row) (key : String) (value : Value) : Row :=
  {row with field := fun k => if k = key then some value else row.field k,
            keys := if key ∈ row.keys then row.keys else row.keys ++ [key]}

def Row.Plain (row : Row) : Prop :=
  (row.kind = "array" ∨ row.kind = "object") ∧ ∀ k, k ∈ row.keys ↔ (row.field k).isSome = true

private theorem write_plain (r : Row) (plain : r.Plain) (key : String) (v : Value) : (r.write key v).Plain := by
  refine ⟨plain.1,?_⟩
  intro k
  by_cases selected : k = key <;> by_cases exists_ : key ∈ r.keys <;> simp [Row.write,selected,exists_,plain.2]

abbrev Heap := Nat → Row

structure Frame where
  source : Nat
  target : Nat
structure State where
  root : Option Value
  stack : List Frame
  next : Nat
  heap : Heap

/-- Events are a depth-first record of actual child reads. Open allocates on
    every visit. Only containers on the active ancestor stack forbid reuse. -/
inductive Event
  | atom (key label : String)
  | number (key label : String) (finite negativeZero : Bool)
  | openNode (key : String) (source : Nat) (array : Bool)
  | close
  | invalid
  deriving Repr

def put (h : Heap) (n : Nat) (row : Row) : Heap := fun i => if i = n then row else h i

def attach (s : State) (key : String) (v : Value) : State :=
  match s.stack with
  | [] => {s with root := some v}
  | f :: _ =>
    let row := s.heap f.target
    {s with heap := put s.heap f.target (row.write key v)}

def allocate (s : State) (array : Bool) : State :=
  {s with next := s.next + 1, heap := put s.heap s.next ⟨Pure.snapKind array,(fun _ => none),[]⟩}

def step (s : State) : Event → Option State
  | .atom k a => some (attach s k (.atom a))
  | .number k a finite neg => if Pure.snapInvalidNumber finite neg then none else some (attach s k (.atom a))
  | .openNode k src array => do
    guard (!Pure.snapRejectCycle (s.stack.any fun f => f.source == src))
    let stored := attach (allocate s array) k (.ref s.next)
    return {stored with stack := ⟨src,s.next⟩ :: s.stack}
  | .close => match s.stack with
    | [] => none
    | _ :: tail => some {s with stack := tail}
  | .invalid => none

def start (limit : Nat) (input : Heap) : State := ⟨none,[],limit,input⟩

/-- Accept exactly one complete root tree. A failure in the source walk or
    host read has no published snapshot, even if temporary allocations exist. -/
def walk : State → List Event → Option State
  | s, [] => if s.stack.isEmpty && s.root.isSome then some s else none
  | s, e :: es => do
    guard (!(Pure.snapRoot s.stack.isEmpty && s.root.isSome))
    let next ← step s e
    walk next es

def bounded (lo hi : Nat) : Option Value → Prop
  | some (.ref n) => lo ≤ n ∧ n < hi
  | _ => True

structure Closed (base : Nat) (input : Heap) (s : State) : Prop where
  frontier : base ≤ s.next
  root : bounded base s.next s.root
  frames : ∀ f ∈ s.stack, base ≤ f.target ∧ f.target < s.next
  fields : ∀ n, base ≤ n → n < s.next → ∀ k, bounded base s.next ((s.heap n).field k)
  original : ∀ n, n < base → s.heap n = input n
  plain : ∀ n, base ≤ n → n < s.next → (s.heap n).Plain

private theorem widen {lo hi : Nat} {v : Option Value} (h : bounded lo hi v) : bounded lo (hi+1) v := by
  cases v with
  | none => trivial
  | some x => cases x with
    | atom => trivial
    | ref => exact ⟨h.1,Nat.lt_succ_of_lt h.2⟩

private theorem attach_closed (s : State) (h : Closed b input s) (k : String) (v : Value)
    (valid : bounded b s.next (some v)) : Closed b input (attach s k v) := by
  cases stack : s.stack with
  | nil => simpa [attach,stack] using
      (show Closed b input {s with root := some v} from ⟨h.frontier,valid,h.frames,h.fields,h.original,h.plain⟩)
  | cons top tail =>
    have addr := h.frames top (by simp [stack])
    simp only [attach,stack]
    refine ⟨h.frontier,h.root,(by simpa only [stack] using h.frames),?_,?_,?_⟩
    · intro n lo hi key
      by_cases target : n = top.target
      · by_cases same : key = k <;> simp [put,Row.write,target,same,valid,h.fields top.target addr.1 addr.2 key]
      · simpa [put,target] using h.fields n lo hi key
    · intro n old
      have different : n ≠ top.target := by omega
      simpa [put,different] using h.original n old
    · intro n lo hi
      by_cases target : n = top.target
      · simpa [put,target] using write_plain _ (h.plain top.target addr.1 addr.2) k v
      · simpa [put,target] using h.plain n lo hi

private theorem allocate_closed (s : State) (h : Closed b input s) (array : Bool) :
    Closed b input (allocate s array) := by
  refine ⟨Nat.le_succ_of_le h.frontier,widen h.root,?_,?_,?_,?_⟩
  · intro f member
    obtain ⟨lo,hi⟩ := h.frames f member
    exact ⟨lo,Nat.lt_succ_of_lt hi⟩
  · intro n lo hi k
    change n < s.next + 1 at hi
    by_cases fresh : n = s.next
    · simp [allocate,put,fresh,bounded]
    · simpa [allocate,put,fresh] using widen (h.fields n lo (by omega) k)
  · intro n old
    have different : n ≠ s.next := Nat.ne_of_lt (Nat.lt_of_lt_of_le old h.frontier)
    simpa [allocate,put,different] using h.original n old
  · intro n lo hi
    change n < s.next+1 at hi
    by_cases fresh : n = s.next
    · cases array <;> simp [allocate,put,fresh,Row.Plain,Pure.snapKind]
    · simpa [allocate,put,fresh] using h.plain n lo (by omega)

private theorem attach_next (s : State) (k : String) (v : Value) :
    (attach s k v).next = s.next := by cases h : s.stack <;> simp [attach,h]

/-- The root slot or the field of the parent that issued this child read. -/
def assignedSlot (parent : List Frame) (key : String) (t : State) : Option Value :=
  match parent with
  | [] => t.root
  | f :: _ => (t.heap f.target).field key

theorem assigned_value (s : State) (key : String) (v : Value) :
    assignedSlot s.stack key (attach s key v) = some v := by
  cases stack : s.stack <;> simp [assignedSlot,attach,stack,put,Row.write]

theorem allocation_contents (s t : State) (h : Closed b input s) (key : String)
    (src : Nat) (array : Bool) (ok : step s (.openNode key src array) = some t) :
    t.next = s.next + 1 ∧ assignedSlot s.stack key t = some (.ref s.next) ∧
    (t.heap s.next).kind = Pure.snapKind array ∧ ∀ child, (t.heap s.next).field child = none := by
  by_cases cycle : s.stack.any (fun f => f.source == src) = true
  · simp [step,Pure.snapRejectCycle,cycle,guard] at ok
  · simp [step,Pure.snapRejectCycle,cycle,guard] at ok
    subst t
    cases stack : s.stack with
    | nil => simp [assignedSlot,attach,allocate,stack,put]
    | cons f rest =>
      have bound := h.frames f (by simp [stack])
      have other : s.next ≠ f.target := Nat.ne_of_gt bound.2
      simp [assignedSlot,attach,allocate,stack,put,other,Row.write]

private theorem step_closed (s t : State) (h : Closed b input s) (e : Event) (ok : step s e = some t) :
    Closed b input t := by
  cases e with
  | invalid => contradiction
  | atom k a =>
    cases ok
    exact attach_closed _ h _ _ trivial
  | number k a finite neg =>
    simp only [step] at ok
    split at ok <;> cases ok
    exact attach_closed _ h _ _ trivial
  | close =>
    cases stack : s.stack with
    | nil => simp [step,stack] at ok
    | cons f tail =>
      simp [step,stack] at ok
      subst t
      exact ⟨h.frontier,h.root,fun a member => h.frames a (by simp [stack,member]),h.fields,h.original,h.plain⟩
  | openNode k src array =>
    by_cases active : s.stack.any (fun f => f.source == src) = true
    · simp [step,Pure.snapRejectCycle,active,guard] at ok
    · simp [step,Pure.snapRejectCycle,active,guard] at ok
      subst t
      let stored := attach (allocate s array) k (.ref s.next)
      have props : Closed b input stored := attach_closed _ (allocate_closed s h array) _ _
        ⟨h.frontier,Nat.lt_succ_self _⟩
      have next : stored.next = s.next + 1 := attach_next ..
      refine ⟨props.frontier,props.root,?_,props.fields,props.original,props.plain⟩
      intro f member
      change f ∈ ⟨src,s.next⟩ :: s.stack at member
      change b ≤ f.target ∧ f.target < stored.next
      rw [next]
      rcases List.mem_cons.mp member with eq | old
      · subst f
        exact ⟨h.frontier,Nat.lt_succ_self _⟩
      · have bound := h.frames f old
        exact ⟨bound.1,Nat.lt_succ_of_lt bound.2⟩

private theorem walk_closed (es : List Event) (s t : State) (h : Closed b input s)
    (ok : walk s es = some t) : Closed b input t := by
  induction es generalizing s with
  | nil => simp only [walk] at ok; split at ok <;> cases ok; exact h
  | cons e es ih =>
    cases advance : step s e with
    | none => by_cases stop : Pure.snapRoot s.stack.isEmpty && s.root.isSome <;>
        simp [walk,advance,stop,guard] at ok
    | some u =>
      by_cases stop : Pure.snapRoot s.stack.isEmpty && s.root.isSome
      · simp [walk,advance,stop,guard] at ok
      · exact ih u (step_closed s u h e advance) (by simpa [walk,advance,stop,guard] using ok)

theorem snapshot_closed (base : Nat) (input : Heap) (events : List Event) (s : State)
    (ok : walk (start base input) events = some s) : Closed base input s := by
  apply walk_closed events (start base input) s _ ok
  exact ⟨Nat.le_refl _,trivial,by simp [start],fun n lo hi _ => False.elim (Nat.not_lt_of_ge lo hi),
    fun _ _ => rfl,fun n lo hi => False.elim (Nat.not_lt_of_ge lo hi)⟩

def follow (heap : Heap) : Option Value → List String → Option Value
  | v, [] => v
  | some (.ref n), k :: ks => follow heap ((heap n).field k) ks
  | _, _ :: _ => none

theorem path_preserved (s : State) (h : Closed b input s) (later : Heap)
    (owned : ∀ n, b ≤ n → n < s.next → later n = s.heap n)
    (v : Option Value) (hv : bounded b s.next v) (path : List String) :
    follow later v path = follow s.heap v path := by
  induction path generalizing v with
  | nil => rfl
  | cons k ks ih =>
    cases v with
    | none => rfl
    | some x => cases x with
      | atom => rfl
      | ref n =>
        have bound : b ≤ n ∧ n < s.next := hv
        simp only [follow,owned n bound.1 bound.2]
        exact ih _ (h.fields n bound.1 bound.2 k)

theorem caller_edits_preserve_snapshot (base : Nat) (input later : Heap) (events : List Event)
    (s : State) (ok : walk (start base input) events = some s)
    (callerOnly : ∀ n, base ≤ n → n < s.next → later n = s.heap n) (path : List String) :
    follow later s.root path = follow s.heap s.root path :=
  let h := snapshot_closed base input events s ok
  path_preserved _ h _ callerOnly _ h.root path

theorem reachable_owned (s : State) (h : Closed b input s) (v : Option Value)
    (hv : bounded b s.next v) (path : List String) : bounded b s.next (follow s.heap v path) := by
  induction path generalizing v with
  | nil => exact hv
  | cons k ks ih =>
    cases v with
    | none => trivial
    | some x => cases x with
      | atom => trivial
      | ref n =>
        exact ih _ (h.fields n hv.1 hv.2 k)

/-- Rows may be replaced wholesale, so this includes changes of any own
    property, removal of keys, and changes to shared source descendants. -/
def change (heap : Heap) (writes : List (Nat × Row)) : Heap :=
  writes.foldl (fun h (n,row) => put h n row) heap

private theorem change_elsewhere (heap : Heap) (writes : List (Nat × Row)) (address : Nat)
    (apart : ∀ w ∈ writes, w.1 ≠ address) : change heap writes address = heap address := by
  induction writes generalizing heap with
  | nil => rfl
  | cons w ws ih =>
    have other := apart w (by simp)
    change change (put heap w.1 w.2) ws address = _
    rw [ih _ (fun x mem => apart x (by simp [mem]))]
    simp [put,Ne.symm other]

theorem original_writes_preserve_every_path (base : Nat) (input : Heap) (events : List Event)
    (s : State) (ok : walk (start base input) events = some s) (writes : List (Nat × Row))
    (old : ∀ w ∈ writes, w.1 < base) (path : List String) :
    follow (change s.heap writes) s.root path = follow s.heap s.root path := by
  apply caller_edits_preserve_snapshot base input _ events s ok _ path
  intro n lo _
  exact change_elsewhere _ _ _ (fun w mem => Nat.ne_of_lt (Nat.lt_of_lt_of_le (old _ mem) lo))

def sources (events : List Event) : List Nat := events.filterMap fun
  | .openNode _ src _ => some src
  | _ => none

/-- Finite labels for JS identities. Label input objects before destination
    allocations, including any additional objects still owned by the caller. -/
def freshBase (labels : List Nat) := labels.foldr max 0 + 1

private theorem below_base (labels : List Nat) (n : Nat) (mem : n ∈ labels) : n < freshBase labels := by
  induction labels with
  | nil => contradiction
  | cons hd tl ih =>
    change n < max hd (tl.foldr max 0) + 1
    rcases List.mem_cons.mp mem with eq | member
    · subst n; exact Nat.lt_succ_of_le (Nat.le_max_left ..)
    · exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ (ih member)) (Nat.le_max_right ..))

theorem reachable_is_fresh (input : Heap) (events : List Event) (other : List Nat) (s : State)
    (ok : walk (start (freshBase (sources events ++ other)) input) events = some s)
    (path : List String) (address : Nat) (found : follow s.heap s.root path = some (.ref address)) :
    address ∉ sources events ++ other := by
  have h := snapshot_closed _ _ _ _ ok
  have bound := reachable_owned _ h _ h.root path
  rw [found] at bound
  intro mem
  exact Nat.not_lt_of_ge bound.1 (below_base _ _ mem)

def minted (fields : StockToolFields.Fields Value) (s : State) : StockToolFields.Fields Value := fun k =>
  if k = Pure.snapMintedKey then s.root else fields k

private theorem untouched (edits : List (StockToolFields.Edit Value)) (f : StockToolFields.Fields Value)
    (fixed : ∀ e ∈ edits, e.1 ≠ "arguments") : StockToolFields.applyEdits f edits "arguments" = f "arguments" := by
  induction edits generalizing f with
  | nil => rfl
  | cons e es ih =>
    have miss := fixed e (by simp)
    change StockToolFields.applyEdits _ es "arguments" = _
    rw [ih _ (fun x hx => fixed x (by simp [hx]))]
    simp [Ne.symm miss]

/-- For a body admitted by the stock prepare/dispatch chain, follow the
    argument actually delivered to the tool, including across a caller edit
    during approval. The frame still holds the minted snapshot at handoff. -/
theorem delivered_argument_isolated (base : Nat) (input : Heap) (events : List Event) (s : State)
    (copied : walk (start base input) events = some s)
    (ref target : String) (read : String → BranchSemantics.Read S) (initial : S) (advance : S → S)
    (schedulerOK order lookup budget deadlineOK checkpointAbort : Bool) (flush : Checkpoint.Status)
    (fields : StockToolFields.Fields Value) (edits : List (StockToolFields.Edit Value)) (deadline fused : Value)
    (seen : BranchSemantics.Reads) (used : StockToolFields.Use Value)
    (held : ∀ e ∈ edits, e.1 ≠ Pure.snapMintedKey)
    (entered : StockToolFields.withStockFields ref read initial advance schedulerOK order lookup budget
      deadlineOK checkpointAbort flush (minted fields s) edits deadline fused = some (target,seen,used))
    (writes : List (Nat × Row)) (old : ∀ w ∈ writes, w.1 < base) (path : List String) :
    target = ref ∧ used.args = s.root ∧ follow (change s.heap writes) used.args path = follow s.heap s.root path := by
  obtain ⟨useEq,identity,_⟩ := (StockToolFields.admitted_payload_iff ..).mp entered
  have exactArgs : used.args = s.root := by
    rw [useEq]
    exact untouched edits (minted fields s) held
  exact ⟨identity,exactArgs,exactArgs ▸ original_writes_preserve_every_path base input events s copied writes old path⟩

end HarnessSecurity.SnapshotIsolation
