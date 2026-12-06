import RestoredDispatch
import «DispatchGuardsProgram.types»

namespace HarnessSecurity.LiveGuards
open RestoredDispatch

/-- layer names a scope (zero is global); slot names one Symbol registration
    within that scope, across replacements of its layer. Re-registering even the same callback creates a fresh slot. -/
structure Handle where
  layer : Nat
  slot : Nat
  deriving DecidableEq, Repr, BEq

inductive Edit
  | append (layer : Nat)
  | remove (key : Handle)
  deriving DecidableEq, Repr

structure Layer where
  id : Nat
  fresh : Nat
  live : List Nat
  pending : List Nat
  opened : Bool := false
  attached : Bool := true
  deriving Repr

/-- At scan entry the layer identities are captured in global-to-local order.
    A table may already have holes from earlier undo calls. -/
structure RegistrationTable where
  id : Nat
  fresh : Nat
  slots : List Nat

def beginLayer (t : RegistrationTable) : Layer :=
  ⟨t.id, t.fresh, t.slots, t.slots, false, true⟩

/-- A future layer opens its iterator when reached. A current layer follows
    appends to its captured Map only until that Map is drained. Draining a
    scoped layer also removes that object from the store, even before its
    iterator opens. Later registrations use a new object outside the snapshot. -/
def edit (l : Layer) : Edit → Layer
  | .append target =>
    if target != l.id then l else
      {l with fresh := l.fresh + 1, live := l.live ++ [l.fresh],
              pending := if l.attached then l.pending ++ [l.fresh] else l.pending}
  | .remove k =>
    if k.layer != l.id || !l.live.contains k.slot then l else
      let left := l.live.erase k.slot
      {l with live := left, pending := l.pending.erase k.slot,
              attached := l.attached && !(Pure.dgReclaimLayer (l.id != 0) left.isEmpty ||
                (l.opened && Pure.dgReplaceTable left.length true))}

/-- A failed/stale disposer cannot remove a new Symbol. For a live disposer
    its captured map is the current map, even when the iterator has detached. -/
theorem absent_remove (l : Layer) (k : Handle) (absent : k.slot ∉ l.live) :
    edit l (.remove k) = l := by simp [edit,absent]

/-- Draining the scoped object detaches even an unopened iterator from the
    replacement layer. An opened global iterator similarly retains its old Map. -/
theorem drain_detaches (l : Layer) (slot : Nat) (lastOne : l.live = [slot])
    (scopeOrOpen : l.id ≠ 0 ∨ l.opened = true) :
    (edit l (.remove ⟨l.id,slot⟩)).attached = false := by
  rcases scopeOrOpen with scope | opened
  · simp [edit,lastOne,scope,Pure.dgReclaimLayer]
  · simp [edit,lastOne,opened,Pure.dgReclaimLayer,Pure.dgReplaceTable]

/-- With native Map insertion order, a new Symbol joins the end of this
    layer's remaining scan exactly while the scan is attached. -/
theorem append_pending (l : Layer) :
    (edit l (.append l.id)).pending =
      if l.attached then l.pending ++ [l.fresh] else l.pending := by simp [edit]

def modify (ls : List Layer) (e : Edit) := ls.map (fun l => edit l e)

def pull : List Layer → Option (Handle × List Layer)
  | [] => none
  | l :: ls => match l.pending with
    | [] => pull ls
    | k :: tail => some (⟨l.id,k⟩, {l with pending := tail, opened := true} :: ls)

structure Reply where
  edits : List Edit
  answer : Guard

structure Observation where
  calls : List (Handle × Guard)
  /-- none means the supplied callback schedule ended before the scan. -/
  result : Option Guard

def run (layers : List Layer) : List Reply → Observation
  | [] => ⟨[], if (pull layers).isNone then some .pass else none⟩
  | r :: rs => match pull layers with
    | none => ⟨[], some .pass⟩
    | some (key, rest) =>
      let next := match r.answer with
        | .pass => run (r.edits.foldl modify rest) rs
        | g => ⟨[], some (normalized g)⟩
      ⟨(key,r.answer) :: next.calls, next.result⟩

def pending (k : Handle) (ls : List Layer) : Prop :=
  ∃ l ∈ ls, l.id = k.layer ∧ k.slot ∈ l.pending

private theorem edit_keeps (l : Layer) (k : Handle) (e : Edit) (other : e ≠ .remove k)
    (layer : l.id = k.layer) (mem : k.slot ∈ l.pending) :
    (edit l e).id = k.layer ∧ k.slot ∈ (edit l e).pending := by
  cases e with
  | append target =>
    simp only [edit]; split
    · exact ⟨layer, mem⟩
    · refine ⟨layer, ?_⟩
      split <;> simp [mem]
  | remove h =>
    simp only [edit]; split
    · exact ⟨layer, mem⟩
    · rename_i applied
      have same : h.layer = l.id := by simpa using (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr applied)).1
      have ne : k.slot ≠ h.slot := by
        intro eq
        apply other
        congr 1
        cases h; cases k; simp_all
      exact ⟨layer, (List.mem_erase_of_ne ne).mpr mem⟩

private theorem edits_keep (ls : List Layer) (k : Handle) (es : List Edit)
    (kept : .remove k ∉ es) (p : pending k ls) : pending k (es.foldl modify ls) := by
  induction es generalizing ls with
  | nil => exact p
  | cons e es ih =>
    apply ih _ (by simp_all)
    obtain ⟨l,inLs,id,mem⟩ := p
    exact ⟨edit l e, List.mem_map.mpr ⟨l,inLs,rfl⟩,
      edit_keeps l k e (by intro h; simp_all) id mem⟩

private theorem pull_keeps (k : Handle) (ls : List Layer) (p : pending k ls) :
    ∃ head rest, pull ls = some (head,rest) ∧ (head = k ∨ pending k rest) := by
  induction ls with
  | nil => simp [pending] at p
  | cons l ls ih =>
    obtain ⟨w,member,id,mem⟩ := p
    cases h : l.pending with
    | nil =>
      simp only [pull,h]
      apply ih
      rcases List.mem_cons.mp member with rfl | later
      · simp_all
      · exact ⟨w,later,id,mem⟩
    | cons x xs =>
      refine ⟨⟨l.id,x⟩, {l with pending := xs, opened := true} :: ls, by simp [pull,h], ?_⟩
      rcases List.mem_cons.mp member with rfl | later
      · rw [h] at mem
        rcases List.mem_cons.mp mem with head | tail
        · left; cases k; simp_all
        · exact Or.inr ⟨_,List.mem_cons_self ..,id,tail⟩
      · exact Or.inr ⟨_,List.mem_cons_of_mem _ later,id,mem⟩

/-- Only replies consumed by actual callbacks contribute edits. -/
def removedDuring (k : Handle) (o : Observation) (rs : List Reply) : Prop :=
  ∃ pair ∈ o.calls.zip rs, Edit.remove k ∈ pair.2.edits

theorem pass_accounts_for_guard (layers : List Layer) (k : Handle) (rs : List Reply)
    (present : pending k layers) (allow : (run layers rs).result = some .pass) :
    k ∈ (run layers rs).calls.map Prod.fst ∨ removedDuring k (run layers rs) rs := by
  induction rs generalizing layers with
  | nil =>
    obtain ⟨_,_,take,_⟩ := pull_keeps k layers present
    simp [run,take] at allow
  | cons r rs ih =>
    obtain ⟨head,rest,take,progress⟩ := pull_keeps k layers present
    cases ans : r.answer with
    | pass =>
      simp only [run,take,ans,List.map_cons,List.mem_cons,removedDuring,List.zip_cons_cons] at allow ⊢
      rcases progress with eq | p
      · exact Or.inl (Or.inl eq.symm)
      · by_cases removed : .remove k ∈ r.edits
        · exact Or.inr ⟨((head, .pass),r),Or.inl rfl,removed⟩
        · rcases ih _ (edits_keep rest k r.edits removed p) allow with visited | ⟨pair,member,rm⟩
          · exact Or.inl (Or.inr visited)
          · exact Or.inr ⟨pair,Or.inr member,rm⟩
    | reason msg => simp [run,take,ans,normalized] at allow
    | denial msg info => simp [run,take,ans,normalized] at allow
    | raised => simp [run,take,ans,normalized] at allow

theorem completed_first (layers : List Layer) (rs : List Reply) (g : Guard)
    (done_ : (run layers rs).result = some g) :
    first ((run layers rs).calls.map Prod.snd) = g := by
  induction rs generalizing layers with
  | nil =>
    cases h : pull layers <;> simp_all [run,first]
  | cons r rs ih =>
    cases h : pull layers with
    | none => simpa [run,h,first] using done_
    | some pair =>
      obtain ⟨key,rest⟩ := pair
      cases a : r.answer with
      | pass =>
        simp only [run,h,a,List.map_cons,first] at done_ ⊢
        exact ih _ done_
      | reason msg => simpa [run,h,a,first,normalized] using done_
      | denial msg info => simpa [run,h,a,first,normalized] using done_
      | raised => simpa [run,h,a,first,normalized] using done_

/-- Count native entries after this scan, using the existing DSH approval,
    preparation and execute-waterfall model. A suspended scan has no entry. -/
def bodyCount (gate : String) (a : Attempt) (st : Approval.Stages)
    (layers : List Layer) (rs : List Reply) (d : Waterfall.Dispatch) :=
  let o := run layers rs
  match o.result with
  | none => 0
  | some _ => bodies gate a st (o.calls.map Prod.snd) d

theorem entry_requires_pass (gate : String) (a : Attempt) (st : Approval.Stages)
    (layers : List Layer) (rs : List Reply) (d : Waterfall.Dispatch)
    (entered : bodyCount gate a st layers rs d = 1) :
    (run layers rs).result = some .pass ∧ ∀ g ∈ (run layers rs).calls.map Prod.snd, g = .pass := by
  cases done_ : (run layers rs).result with
  | none => simp [bodyCount,done_] at entered
  | some g =>
    simp only [bodyCount,done_,bodies] at entered
    have prepared := ((Waterfall.native_entry_iff _).mp entered).1
    cases dispatch : dispatches gate a st ((run layers rs).calls.map Prod.snd) with
    | false => simp [dispatch] at prepared
    | true =>
      have clear := ((dispatch_iff ..).mp dispatch).2.2.2.2.1
      have eg := (completed_first _ _ _ done_).symm.trans ((all_pass_iff _).mpr clear)
      exact ⟨congrArg some eg,clear⟩

theorem stopped_excludes_body (gate : String) (a : Attempt) (st : Approval.Stages)
    (layers : List Layer) (rs : List Reply) (d : Waterfall.Dispatch)
    (stopped : (run layers rs).result ≠ some .pass) : bodyCount gate a st layers rs d = 0 := by
  have bound : bodyCount gate a st layers rs d ≤ 1 := by
    cases h : (run layers rs).result <;> simp only [bodyCount,h]
    · decide
    · exact at_most_once ..
  by_contra nonzero
  have enters : bodyCount gate a st layers rs d = 1 := by omega
  exact stopped (entry_requires_pass _ _ _ _ _ _ enters).1

theorem entry_accounts_for_registration (gate : String) (a : Attempt) (st : Approval.Stages)
    (tables : List RegistrationTable) (k : Handle) (rs : List Reply) (d : Waterfall.Dispatch)
    (registered : ∃ t ∈ tables, t.id = k.layer ∧ k.slot ∈ t.slots)
    (entered : bodyCount gate a st (tables.map beginLayer) rs d = 1) :
    (k, Guard.pass) ∈ (run (tables.map beginLayer) rs).calls ∨
    removedDuring k (run (tables.map beginLayer) rs) rs := by
  let layers := tables.map beginLayer
  change bodyCount gate a st layers rs d = 1 at entered
  change (k, Guard.pass) ∈ (run layers rs).calls ∨ removedDuring k (run layers rs) rs
  obtain ⟨t,member,id,mem⟩ := registered
  have present : pending k layers := ⟨beginLayer t,List.mem_map.mpr ⟨t,member,rfl⟩,id,mem⟩
  obtain ⟨done_,clear⟩ := entry_requires_pass _ _ _ _ _ _ entered
  rcases pass_accounts_for_guard layers k rs present done_ with visited | removed
  · obtain ⟨⟨slot,answer⟩,seen,rfl⟩ := List.mem_map.mp visited
    have eq := clear answer (List.mem_map.mpr ⟨_,seen,rfl⟩)
    exact Or.inl (by simpa [eq] using seen)
  · exact Or.inr removed

end HarnessSecurity.LiveGuards
