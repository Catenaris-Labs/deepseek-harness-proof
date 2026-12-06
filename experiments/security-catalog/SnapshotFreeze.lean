import SnapshotIsolation

namespace HarnessSecurity.SnapshotFreeze
open SnapshotIsolation

/-- The head is the next pop. The source pushes property tasks in reverse key
    order, so the first enumerable key is read first. A property is read when
    its own task runs. Ordinary snapshot fields are stable own data slots. -/
inductive Task | visit (v : Option Value) | property (n : Nat) (key : String)
  deriving DecidableEq, Repr

structure Machine where
  pending : List Task
  frozen : List Nat
  deriving Repr

def Task.value (heap : Heap) : Task → Option Value
  | .visit v => v
  | .property n key => (heap n).field key

abbrev Enumeration := Nat → List String

def isSignal (heap : Heap) (n : Nat) := (heap n).kind == "signal"

def advance (heap : Heap) (keys : Enumeration) (t : Task) (rest : List Task) (seen : List Nat) : Machine :=
  match t with
  | .property n k => ⟨.visit ((heap n).field k) :: rest,seen⟩
  | .visit (some (.ref n)) =>
    if Pure.freezeSkip (isSignal heap n) (decide (n ∈ seen)) then ⟨rest,seen⟩
    else ⟨(keys n).map (.property n) ++ rest,n :: seen⟩
  | .visit _ => ⟨rest,seen⟩

def run (heap : Heap) (keys : Enumeration) : Nat → Machine → Option (List Nat)
  | _, ⟨[],seen⟩ => some seen
  | 0, ⟨_ :: _,_⟩ => none
  | fuel+1, ⟨t :: rest,seen⟩ => run heap keys fuel (advance heap keys t rest seen)

def startFreeze (root : Option Value) : Machine := ⟨[.visit root],[]⟩

def queued (h : Heap) (s : Machine) (n : Nat) : Prop :=
  n ∈ s.frozen ∨ ∃ t ∈ s.pending, t.value h = some (.ref n)

private theorem keep (h : Heap) (keys : Enumeration) (t : Task) (rest : List Task) (seen : List Nat) :
    (∀ x ∈ seen, x ∈ (advance h keys t rest seen).frozen) ∧
    (∀ x ∈ rest, x ∈ (advance h keys t rest seen).pending) := by
  cases t with
  | property => exact ⟨fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩
  | visit v =>
    cases v with
    | none => simp [advance]
    | some x => cases x with
      | atom => simp [advance]
      | ref n =>
        by_cases skip : Pure.freezeSkip (isSignal h n) (decide (n ∈ seen)) = true
        · simp [advance,skip]
        · simp only [advance,skip]
          exact ⟨fun _ m => List.mem_cons_of_mem _ m,fun _ m => List.mem_append_right _ m⟩

private theorem retain_queued (h : Heap) (keys : Enumeration) (t : Task) (rest : List Task)
    (seen : List Nat) (n : Nat) (plain : isSignal h n = false)
    (old : queued h ⟨t :: rest,seen⟩ n) : queued h (advance h keys t rest seen) n := by
  have kept := keep h keys t rest seen
  rcases old with mem | ⟨x,member,read⟩
  · exact Or.inl (kept.1 n mem)
  · rcases List.mem_cons.mp member with eq | tail
    · subst x
      cases t with
      | property addr key =>
        exact Or.inr ⟨.visit ((h addr).field key),by simp [advance],read⟩
      | visit v =>
        change v = some (.ref n) at read
        subst v
        by_cases prior : n ∈ seen <;> simp [queued,advance,Pure.freezeSkip,plain,prior]
    · exact Or.inr ⟨x,kept.2 x tail,read⟩

private theorem new_children (h : Heap) (keys : Enumeration) (t : Task) (rest : List Task)
    (seen : List Nat) (n : Nat) (now : n ∈ (advance h keys t rest seen).frozen) (new_ : n ∉ seen)
    (k : String) (enumerated : k ∈ keys n) (child : Nat) (atKey : (h n).field k = some (.ref child)) :
    queued h (advance h keys t rest seen) child := by
  cases t with
  | property => exact False.elim (new_ now)
  | visit v =>
    cases v with
    | none => exact False.elim (new_ now)
    | some x => cases x with
      | atom => exact False.elim (new_ now)
      | ref addr =>
        by_cases skip : Pure.freezeSkip (isSignal h addr) (decide (addr ∈ seen)) = true
        · simp [advance,skip,new_] at now
        · have eq : n = addr := by simpa [advance,skip,new_] using now
          subst addr
          apply Or.inr
          exact ⟨.property n k,by simp [advance,skip,enumerated],atKey⟩

structure Covered (h : Heap) (keys : Enumeration) (root : Option Value) (s : Machine) : Prop where
  rootCovered : ∀ n, root = some (.ref n) → isSignal h n = false → queued h s n
  children : ∀ n ∈ s.frozen, ∀ k ∈ keys n, ∀ child, (h n).field k = some (.ref child) →
    isSignal h child = false → queued h s child

private theorem cover_step (h : Heap) (keys : Enumeration) (root : Option Value) (t : Task)
    (rest : List Task) (seen : List Nat) (inv : Covered h keys root ⟨t :: rest,seen⟩) :
    Covered h keys root (advance h keys t rest seen) := by
  refine ⟨fun n eq plain => retain_queued _ _ _ _ _ n plain (inv.rootCovered n eq plain),?_⟩
  intro n now k enum child value plain
  by_cases old : n ∈ seen
  · exact retain_queued _ _ _ _ _ child plain (inv.children n old k enum child value plain)
  · exact new_children _ _ _ _ _ n now old k enum child value

private theorem cover_run (h : Heap) (keys : Enumeration) (root : Option Value) (fuel : Nat)
    (s : Machine) (done_ : List Nat) (inv : Covered h keys root s) (finished_ : run h keys fuel s = some done_) :
    Covered h keys root ⟨[],done_⟩ := by
  induction fuel generalizing s with
  | zero =>
    rcases s with ⟨_ | ⟨t,rest⟩,seen⟩
    · cases finished_; exact inv
    · contradiction
  | succ fuel ih =>
    rcases s with ⟨_ | ⟨t,rest⟩,seen⟩
    · cases finished_; exact inv
    · exact ih _ (cover_step _ _ _ t rest seen inv) finished_

private theorem closed_freeze (h : Heap) (keys : Enumeration) (root : Option Value) (fuel : Nat)
    (done_ : List Nat) (finished_ : run h keys fuel (startFreeze root) = some done_) :
    Covered h keys root ⟨[],done_⟩ := by
  apply cover_run _ _ _ _ _ _ _ finished_
  exact ⟨fun n eq _ => Or.inr ⟨.visit root,by simp [startFreeze],eq⟩,by simp [startFreeze]⟩

/-- One visit costs one pop. Each property costs two, including the visit it
    pushes. A fresh object spends its reserved credit for all of its keys. -/
def work : List Task → Nat
  | [] => 0
  | .visit _ :: ts => 1 + work ts
  | .property _ _ :: ts => 2 + work ts

def credit (keys : Enumeration) : List Nat → Nat
  | [] => 0
  | n :: ns => 2 * (keys n).length + credit keys ns

private theorem work_properties (n : Nat) (ks : List String) (rest : List Task) :
    work (ks.map (.property n) ++ rest) = 2 * ks.length + work rest := by
  induction ks with
  | nil => simp
  | cons k ks ih => simp [work,ih]; omega

private theorem credit_append (keys : Enumeration) (xs ys : List Nat) :
    credit keys (xs ++ ys) = credit keys xs + credit keys ys := by
  induction xs with
  | nil => simp [credit]
  | cons x xs ih => simp [credit,ih,Nat.add_assoc]

private theorem separate (xs : List Nat) (n : Nat) (mem : n ∈ xs) :
    ∃ pre post, xs = pre ++ n :: post := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with eq | later
    · subst x; exact ⟨[],xs,rfl⟩
    · obtain ⟨pre,post,eq⟩ := ih later
      exact ⟨x :: pre,post,by simp [eq]⟩

private def reserve (base limit : Nat) (seen remaining_ : List Nat) : Prop :=
  ∀ n, base ≤ n → n < limit → n ∈ seen ∨ n ∈ remaining_

private def inRange (s : State) (base : Nat) (tasks : List Task) : Prop :=
  ∀ t ∈ tasks, bounded base s.next (t.value s.heap)

private theorem range_step (s : State) (closed : Closed b input s) (keys : Enumeration)
    (t : Task) (ts : List Task) (seen : List Nat) (safe : inRange s b (t :: ts)) :
    inRange s b (advance s.heap keys t ts seen).pending := by
  have tail : inRange s b ts := fun task mem => safe task (by simp [mem])
  have head := safe t (by simp)
  cases t with
  | property n k =>
    intro x mem
    rcases List.mem_cons.mp mem with eq | mem
    · subst x; exact head
    · exact tail x mem
  | visit v =>
    cases v with
    | none => exact tail
    | some v => cases v with
      | atom => exact tail
      | ref n =>
        change b ≤ n ∧ n < s.next at head
        by_cases skip : Pure.freezeSkip (isSignal s.heap n) (decide (n ∈ seen)) = true
        · simpa [advance,skip] using tail
        · simp only [advance,skip]
          intro x mem
          rcases List.mem_append.mp mem with fromKeys | old
          · obtain ⟨k,_,rfl⟩ := List.mem_map.mp fromKeys
            exact closed.fields n head.1 head.2 k
          · exact tail x old

private theorem spends (s : State) (keys : Enumeration) (t : Task) (ts : List Task)
    (seen left : List Nat) (available : reserve b s.next seen left) (safe : inRange s b (t :: ts)) :
    let next := advance s.heap keys t ts seen
    ∃ remaining_, reserve b s.next next.frozen remaining_ ∧
      work next.pending + credit keys remaining_ < work (t :: ts) + credit keys left := by
  cases t with
  | property => exact ⟨left,available,by simp [advance,work]⟩
  | visit v =>
    cases v with
    | none => exact ⟨left,available,by simp [advance,work]⟩
    | some x => cases x with
      | atom => exact ⟨left,available,by simp [advance,work]⟩
      | ref n =>
        by_cases skip : Pure.freezeSkip (isSignal s.heap n) (decide (n ∈ seen)) = true
        · exact ⟨left,by simpa [advance,skip] using available,by simp [advance,skip,work]⟩
        · have unmarked : n ∉ seen := by intro old; simp [Pure.freezeSkip,old] at skip
          have bound : b ≤ n ∧ n < s.next := safe (.visit (some (.ref n))) (by simp)
          obtain ⟨pre,post,rfl⟩ := separate left n ((available n bound.1 bound.2).resolve_left unmarked)
          refine ⟨pre ++ post,?_,?_⟩
          · intro m lo hi
            rcases available m lo hi with old | remaining_
            · exact Or.inl (by simp [advance,skip,old])
            · by_cases eq : m = n
              · subst m; exact Or.inl (by simp [advance,skip])
              · exact Or.inr (by simpa [eq] using remaining_)
          · simp only [advance,skip,Bool.false_eq_true,ite_false,work_properties,work,credit_append,credit]
            omega

private theorem finishes (s : State) (closed : Closed b input s) (keys : Enumeration) (fuel : Nat)
    (q : Machine) (left : List Nat) (safe : inRange s b q.pending)
    (available : reserve b s.next q.frozen left)
    (enough : work q.pending + credit keys left ≤ fuel) :
    ∃ done_, run s.heap keys fuel q = some done_ := by
  induction fuel generalizing q left with
  | zero =>
    rcases q with ⟨_ | ⟨t,ts⟩,seen⟩
    · exact ⟨seen,rfl⟩
    · cases t <;> simp [work] at enough
  | succ fuel ih =>
    rcases q with ⟨_ | ⟨t,ts⟩,seen⟩
    · exact ⟨seen,rfl⟩
    · obtain ⟨rest,available',decrease⟩ := spends s keys t ts seen left available safe
      exact ih _ rest (range_step _ closed _ _ _ _ safe) available' (by
        change work (t :: ts) + credit keys left ≤ fuel+1 at enough
        omega)

def fuelBound (s : State) (base : Nat) (keys : Enumeration) :=
  1 + credit keys ((List.range (s.next-base)).map (base+·))

theorem freeze_terminates (s : State) (closed : Closed b input s) (keys : Enumeration) :
    ∃ done_, run s.heap keys (fuelBound s b keys) (startFreeze s.root) = some done_ := by
  apply finishes s closed keys (fuelBound s b keys) (startFreeze s.root) ((List.range (s.next-b)).map (b+·)) _ _ (Nat.le_refl _)
  · intro t member
    have eq : t = .visit s.root := List.mem_singleton.mp member
    subst t; exact closed.root
  · intro n lo hi
    refine Or.inr (List.mem_map.mpr ⟨n-b, List.mem_range.mpr (by omega),by omega⟩)

/-- Object.keys may choose any permutation of the detached object's own keys.
    The copy proof supplies both ordinary-object status and key completeness. -/
def enumerates (s : State) (base : Nat) (keys : Enumeration) : Prop :=
  ∀ n, base ≤ n → n < s.next → ∀ k, k ∈ keys n ↔ k ∈ (s.heap n).keys

private theorem not_signal (r : Row) (ordinary : r.Plain) : (r.kind == "signal") = false := by
  rcases ordinary.1 with a | a <;> simp [a]

theorem every_reachable_frozen (s : State) (closed : Closed b input s) (keys : Enumeration)
    (complete : enumerates s b keys) (fuel : Nat) (done_ : List Nat)
    (finished : run s.heap keys fuel (startFreeze s.root) = some done_)
    (path : List String) (addr : Nat) (found : follow s.heap s.root path = some (.ref addr)) : addr ∈ done_ := by
  have cover := closed_freeze _ _ _ _ _ finished
  have rootMarked : ∀ n, s.root = some (.ref n) → n ∈ done_ := by
    intro n root
    have bounds := closed.root
    rw [root] at bounds
    have covered := cover.rootCovered n root (not_signal _ (closed.plain n bounds.1 bounds.2))
    simpa [queued] using covered
  suffices walk : ∀ (v : Option Value), bounded b s.next v → (∀ n, v = some (.ref n) → n ∈ done_) →
      follow s.heap v path = some (.ref addr) → addr ∈ done_ from walk _ closed.root rootMarked found
  clear found
  induction path with
  | nil => intro v _ mem hit; exact mem _ hit
  | cons k ks ih =>
    intro v boundedAt marked hit
    cases v with
    | none => contradiction
    | some x => cases x with
      | atom => contradiction
      | ref n =>
        have bounds : b ≤ n ∧ n < s.next := boundedAt
        have fieldBound := closed.fields n bounds.1 bounds.2 k
        apply ih _ fieldBound _ hit
        intro child field
        have childBound := fieldBound
        rw [field] at childBound
        have ordinary := closed.plain n bounds.1 bounds.2
        have mem := (complete n bounds.1 bounds.2 k).mpr ((ordinary.2 k).mpr (by simp [field]))
        have covered := cover.children n (marked n rfl) k mem child field
          (not_signal _ (closed.plain child childBound.1 childBound.2))
        simpa [queued] using covered

private theorem follow_more (h : Heap) (v : Option Value) (xs : List String) (k : String) :
    follow h v (xs ++ [k]) = follow h (follow h v xs) [k] := by
  induction xs generalizing v with
  | nil => rfl
  | cons key rest ih =>
    cases v with
    | none => cases rest <;> rfl
    | some x => cases x with
      | atom => cases rest <;> rfl
      | ref => exact ih _

private def fromRoot (heap : Heap) (root : Option Value) (n : Nat) : Prop :=
  ∃ path, follow heap root path = some (.ref n)

private theorem only_reached (h : Heap) (keys : Enumeration) (root : Option Value) (fuel : Nat)
    (s : Machine) (done_ : List Nat) (finish : run h keys fuel s = some done_)
    (seen : ∀ n ∈ s.frozen, fromRoot h root n)
    (pending : ∀ t ∈ s.pending, ∀ n, t.value h = some (.ref n) → fromRoot h root n) :
    ∀ n ∈ done_, fromRoot h root n := by
  induction fuel generalizing s with
  | zero =>
    rcases s with ⟨_ | ⟨t,ts⟩,marked⟩
    · cases finish; exact seen
    · contradiction
  | succ fuel ih =>
    rcases s with ⟨_ | ⟨t,ts⟩,marked⟩
    · cases finish; exact seen
    · have tail : ∀ x ∈ ts, ∀ n, x.value h = some (.ref n) → fromRoot h root n :=
        fun x mem => pending x (List.mem_cons_of_mem _ mem)
      have first := pending t (by simp)
      apply ih _ finish
      · intro n mem
        cases t with
        | property => exact seen n mem
        | visit v => cases v with
          | none => exact seen n mem
          | some v => cases v with
            | atom => exact seen n mem
            | ref addr =>
              by_cases skip : Pure.freezeSkip (isSignal h addr) (decide (addr ∈ marked)) = true
              · exact seen n (by simpa [advance,skip] using mem)
              · have mem' : n = addr ∨ n ∈ marked := by simpa [advance,skip] using mem
                rcases mem' with rfl | old
                · exact first _ rfl
                · exact seen _ old
      · intro x mem n eq
        cases t with
        | property addr k =>
          rcases List.mem_cons.mp mem with same | old
          · subst x; exact first _ eq
          · exact tail x old n eq
        | visit v => cases v with
          | none => exact tail x mem n eq
          | some v => cases v with
            | atom => exact tail x mem n eq
            | ref addr =>
              by_cases skip : Pure.freezeSkip (isSignal h addr) (decide (addr ∈ marked)) = true
              · exact tail x (by simpa [advance,skip] using mem) n eq
              · have member : x ∈ (keys addr).map (.property addr) ++ ts := by simpa [advance,skip] using mem
                rcases List.mem_append.mp member with queuedKey | old
                · obtain ⟨k,_,rfl⟩ := List.mem_map.mp queuedKey
                  obtain ⟨xs,located⟩ := first _ rfl
                  exact ⟨xs ++ [k],by rw [follow_more,located]; exact eq⟩
                · exact tail x old n eq

theorem freeze_exactly_reachable (s : State) (closed : Closed b input s) (keys : Enumeration)
    (complete : enumerates s b keys) (fuel : Nat) (done_ : List Nat)
    (finish : run s.heap keys fuel (startFreeze s.root) = some done_) (addr : Nat) :
    addr ∈ done_ ↔ ∃ path, follow s.heap s.root path = some (.ref addr) := by
  constructor
  · apply only_reached _ _ _ _ _ _ finish _ _ addr
    · simp [startFreeze]
    · intro t mem n found
      have eq : t = .visit s.root := List.mem_singleton.mp mem
      subst t; exact ⟨[],found⟩
  · rintro ⟨path,found⟩
    exact every_reachable_frozen s closed keys complete fuel done_ finish path addr found

/-- A frozen ordinary object's JSON data slots cannot be replaced, added or
    removed via ordinary property operations. Unfrozen rows can be replaced
    wholesale. The result models post-operation contents, independent of
    whether the caller turns a failed write into an exception. -/
def changes (done_ : List Nat) (heap : Heap) (writes : List (Nat × Row)) : Heap :=
  change heap (writes.filter (fun w => !(decide (w.1 ∈ done_))))

theorem frozen_row (done_ : List Nat) (h : Heap) (writes : List (Nat × Row)) (n : Nat) (mem : n ∈ done_) :
    changes done_ h writes n = h n := by
  unfold changes change
  induction writes generalizing h with
  | nil => rfl
  | cons w ws ih =>
    by_cases skip : w.1 ∈ done_
    · simpa [List.filter_cons,skip] using ih h
    · have other : n ≠ w.1 := by rintro rfl; exact skip mem
      rcases w with ⟨addr,row⟩
      change addr ∉ done_ at skip
      simp only [List.filter_cons,skip,decide_false,Bool.not_false,ite_true,List.foldl_cons,ih,put,other,ite_false]

theorem frozen_arguments_stable (s : State) (closed : Closed b input s) (keys : Enumeration)
    (complete : enumerates s b keys) (fuel : Nat) (done_ : List Nat)
    (finished : run s.heap keys fuel (startFreeze s.root) = some done_)
    (writes : List (Nat × Row)) (path : List String) :
    follow (changes done_ s.heap writes) s.root path = follow s.heap s.root path := by
  have stable (prefix_ : List String) (v : Option Value) (located : follow s.heap s.root prefix_ = v) :
      ∀ suffix_ : List String, follow (changes done_ s.heap writes) v suffix_ = follow s.heap v suffix_ := by
    intro suffix_
    induction suffix_ generalizing prefix_ v with
    | nil => rfl
    | cons k ks ih =>
      cases v with
      | none => rfl
      | some x => cases x with
        | atom => rfl
        | ref n =>
          have mem := every_reachable_frozen s closed keys complete fuel done_ finished prefix_ n located
          simp only [follow,frozen_row done_ s.heap writes n mem]
          apply ih (prefix_ ++ [k])
          rw [follow_more,located]
          rfl
  exact stable [] s.root rfl path

/-- The finite copy is traversed completely, and ordinary writes through any
    retained reference (even a reference into the copy) preserve every JSON
    data path used by the admitted tool. Superseding the frame's arguments
    field remains a separate operation on the execution object. -/
theorem admitted_arguments_frozen (base : Nat) (input : Heap) (events : List Event) (s : State)
    (copied : walk (start base input) events = some s) (keys : Enumeration) (complete : enumerates s base keys)
    (ref target : String) (read : String → BranchSemantics.Read S) (initial : S) (advanceHost : S → S)
    (schedulerOK order lookup budget deadlineOK checkpointAbort : Bool) (flush : Checkpoint.Status)
    (fields : StockToolFields.Fields Value) (edits : List (StockToolFields.Edit Value)) (deadline fused : Value)
    (seen : BranchSemantics.Reads) (used : StockToolFields.Use Value)
    (held : ∀ e ∈ edits, e.1 ≠ Pure.snapMintedKey)
    (entered : StockToolFields.withStockFields ref read initial advanceHost schedulerOK order lookup budget
      deadlineOK checkpointAbort flush (minted fields s) edits deadline fused = some (target,seen,used)) :
    ∃ done_, run s.heap keys (fuelBound s base keys) (startFreeze s.root) = some done_ ∧
      target = ref ∧ used.args = s.root ∧ ∀ writes path,
        follow (changes done_ s.heap writes) used.args path = follow s.heap s.root path := by
  have closed := snapshot_closed base input events s copied
  obtain ⟨done_,finish⟩ := freeze_terminates s closed keys
  obtain ⟨identity,args,_⟩ := delivered_argument_isolated base input events s copied ref target read initial advanceHost
    schedulerOK order lookup budget deadlineOK checkpointAbort flush fields edits deadline fused seen used held entered
    [] (by simp) []
  exact ⟨done_,finish,identity,args,fun writes path => args ▸ frozen_arguments_stable s closed keys complete
    _ done_ finish writes path⟩

end HarnessSecurity.SnapshotFreeze
