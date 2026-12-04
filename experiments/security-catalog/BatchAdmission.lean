import ExecutorEntry
import Mathlib.Data.List.Nodup
import Waterfall
import «BatchAdmissionProgram.types»

namespace HarnessSecurity.BatchAdmission
open Pure

structure Group where
  base : Nat
  width : Nat
  index : Nat
  mode : String
  limit : Nat
  flights : List Nat
  aborted : Bool
  deriving BEq

/-- At preparing, startCall has incremented started but the awaited
    startCall has not returned to the nextToStart increment. Everywhere
    else in a live group the two source counters agree. -/
inductive State
  | choose (base : Nat)
  | fill (g : Group)
  | preparing (g : Group)
  | afterStart (g : Group)
  | race (g : Group)
  | skipping (prepared nextSkip : Nat)
  | done (prepared : Nat)
  | failed (prepared : Nat)
  | skipFailed (prepared nextSkip : Nat)
  deriving BEq

structure Tick where
  mode : Option String := some "parallel"
  limit : Nat := 2
  aborted : Bool := false
  /-- Log start, complete/commit, race status or skip, at the current PC. -/
  ok : Bool := true
  /-- none means prepare threw, or scheduler failure won its following check. -/
  preparedKind : Option String := some "dispatch"
  /-- Index returned by the winning in-flight promise, relative to its group. -/
  winner : Nat := 0
  /-- The final committed === started consistency check when the pool is drained. -/
  groupComplete : Bool := true

inductive Event | prepare (index : Nat) | dispatch (index : Nat) | skip (index : Nat) deriving DecidableEq

def position (g : Group) := g.base + g.index

def frontier : State → Nat
  | .choose b | .done b | .failed b | .skipping b _ | .skipFailed b _ => b
  | .fill g | .afterStart g | .race g => position g
  | .preparing g => position g + 1

def pending : State → List Nat
  | .preparing g => [position g]
  | _ => []

def endFill (g : Group) (groupComplete : Bool) : State :=
  if baWait g.flights.length then .race g
  else if g.aborted then .skipping (position g) (position g)
  else if groupComplete then .choose (position g) else .failed (position g)

def beginPrepare (g : Group) (ok : Bool) : State × List Event :=
  if ok then (.preparing g,[.prepare (position g)]) else (.failed (position g),[])

def step (total : Nat) (s : State) (t : Tick) : State × List Event :=
  match s with
  | .choose base =>
    if !baMore base total then (.done base,[]) else match t.mode with
    | none => (.failed base,[])
    | some mode =>
      let width := if baParallel mode then total-base else 1
      (.fill ⟨base,width,0,mode,t.limit,[],t.aborted⟩,[])
  | .fill g =>
    if !baMayStart g.aborted g.index g.width g.flights.length g.limit then (endFill g t.groupComplete,[])
    else if baReclassify g.index g.mode then match t.mode with
      | none => (.failed (position g),[])
      | some m => if baBarrier m then (endFill g t.groupComplete,[]) else beginPrepare g t.ok
    else beginPrepare g t.ok
  | .preparing g =>
    match t.preparedKind with
    | none => (.failed (position g + 1),[])
    | some k =>
      let next := {g with index := g.index+1}
      if wfDispatchArm k then
        (.afterStart {next with flights := g.flights ++ [g.index]},[.dispatch (position g)])
      else if baImmediate k then (.afterStart next,[]) else (.failed (position g + 1),[])
  | .afterStart g => if t.ok then (.fill {g with aborted := g.aborted || t.aborted},[]) else (.failed (position g),[])
  | .race g =>
    if !g.flights.contains t.winner then (s,[]) else
    let next := {g with flights := g.flights.erase t.winner}
    if t.ok then (.fill {next with aborted := g.aborted || t.aborted},[]) else (.failed (position g),[])
  | .skipping old i =>
    if i < total then
      if t.ok then (.skipping old (i+1),[.skip i]) else (.skipFailed old i,[])
    else (.done old,[])
  | .done _ | .failed _ | .skipFailed _ _ => (s,[])

/-- Validation precedes planning and BatchSettlement construction.
    supplied/integerValue/belowOne are JS undefined, Number.isInteger and < 1 observations. -/
def entry (supplied integerValue belowOne : Bool) : Except String State :=
  if baInvalidLimit supplied integerValue belowOne then .error baLimitMessage else .ok (.choose 0)

theorem admission_limit_iff (supplied integerValue belowOne : Bool) :
    entry supplied integerValue belowOne = .ok (.choose 0) ↔
    supplied = false ∨ (integerValue = true ∧ belowOne = false) := by
  cases supplied <;> cases integerValue <;> cases belowOne <;> simp [entry,baInvalidLimit]

def run (n : Nat) : State → List Tick → State × List Event
  | s,[] => (s,[])
  | s,t::ts =>
    let (s',ev) := step n s t
    let (last,rest) := run n s' ts
    (last,ev ++ rest)

def prep : Event → Option Nat | .prepare i => some i | _ => none
def sent : Event → Option Nat | .dispatch i => some i | _ => none

private theorem end_fill_frontier (g : Group) (b : Bool) : frontier (endFill g b) = position g := by
  cases h : baWait g.flights.length <;> cases a : g.aborted <;> cases b <;> simp [endFill,h,a,frontier]

private theorem end_fill_pending (g : Group) (b : Bool) : pending (endFill g b) = [] := by
  cases h : baWait g.flights.length <;> cases a : g.aborted <;> cases b <;> simp [endFill,h,a,pending]

private def Accounting (s : State) (out : State × List Event) : Prop :=
  frontier out.1 = frontier s + (out.2.filterMap prep).length ∧
  out.2.filterMap prep = (List.range (out.2.filterMap prep).length).map (frontier s + ·) ∧
  ((out.2.filterMap sent) ++ pending out.1).Sublist (pending s ++ out.2.filterMap prep)

private theorem one_step (n : Nat) (s : State) (t : Tick) : Accounting s (step n s t) := by
  cases s <;> simp only [step,beginPrepare]
  all_goals repeat' split
  all_goals simp only [Accounting,end_fill_frontier,end_fill_pending]
  all_goals simp [frontier,pending,position,prep,sent,List.filterMap_cons,List.range_succ,Nat.add_assoc]

/-- Source cursors determine a contiguous prefix, for every finite observation
    prefix (including an unresolved prepare, abort, or draining exception). -/
theorem prepared_range (n : Nat) (s : State) (ts : List Tick) :
    frontier (run n s ts).1 = frontier s + ((run n s ts).2.filterMap prep).length ∧
    (run n s ts).2.filterMap prep = (List.range ((run n s ts).2.filterMap prep).length).map (frontier s + ·) := by
  induction ts generalizing s with
  | nil => simp [run]
  | cons t ts ih =>
    have single := one_step n s t
    unfold Accounting at single
    obtain ⟨count,prefixIds,_⟩ := single
    obtain ⟨finalCount,suffixIds⟩ := ih (step n s t).1
    simp only [run,List.filterMap_append,List.length_append]
    constructor
    · omega
    · rw [List.range_add,List.map_append,List.map_map]
      exact congrArg₂ List.append prefixIds (by simpa only [count,Function.comp_def,Nat.add_assoc] using suffixIds)

theorem dispatches_from_preparations (n : Nat) (s : State) (ts : List Tick) :
    ((run n s ts).2.filterMap sent).Sublist (pending s ++ (run n s ts).2.filterMap prep) := by
  induction ts generalizing s with
  | nil => simp [run]
  | cons t ts ih =>
    have single := one_step n s t
    unfold Accounting at single
    have first := single.2.2
    have later := ih (step n s t).1
    simp only [run,List.filterMap_append]
    exact (later.append_left _).trans (by simpa [List.append_assoc] using first.append_right ((run n (step n s t).1 ts).2.filterMap prep))

theorem per_batch_position_once (n : Nat) (ts : List Tick) :
    ((run n (.choose 0) ts).2.filterMap sent).Nodup := by
  have range := (prepared_range n (.choose 0) ts).2
  simp [frontier] at range
  have unique : ((run n (.choose 0) ts).2.filterMap prep).Nodup := by
    exact range ▸ List.nodup_range
  exact unique.sublist (by simpa [pending] using dispatches_from_preparations n (.choose 0) ts)

def within (n : Nat) : State → Prop
  | .choose b | .failed b | .done b => b ≤ n
  | .skipping b i | .skipFailed b i => b ≤ i ∧ i ≤ n
  | .fill g | .race g | .afterStart g => g.base + g.width ≤ n ∧ g.index ≤ g.width
  | .preparing g => g.base + g.width ≤ n ∧ g.index < g.width

private theorem end_fill_within (n : Nat) (g : Group) (b : Bool) (h : g.base + g.width ≤ n ∧ g.index ≤ g.width) :
    within n (endFill g b) := by
  cases w : baWait g.flights.length <;> cases a : g.aborted <;> cases b <;> simp [endFill,w,a,within,position] <;> omega

private theorem within_step (n : Nat) (s : State) (t : Tick) (ok : within n s) :
    within n (step n s t).1 := by
  cases s <;> simp only [within] at ok <;> simp only [step,beginPrepare]
  all_goals repeat' split
  all_goals first | exact end_fill_within _ _ _ ok | skip
  all_goals simp_all [within,position,baMayStart,baMore] <;> omega

theorem run_within (n : Nat) (s : State) (ts : List Tick) (ok : within n s) : within n (run n s ts).1 := by
  induction ts generalizing s with
  | nil => exact ok
  | cons t ts ih => exact ih (step n s t).1 (within_step n s t ok)

theorem batch_prepares_prefix (n : Nat) (ts : List Tick) :
    ∃ k ≤ n, (run n (.choose 0) ts).2.filterMap prep = List.range k := by
  have ⟨count,indices⟩ := prepared_range n (.choose 0) ts
  have valid := run_within n (.choose 0) ts (Nat.zero_le n)
  have bound : ∀ s, within n s → frontier s ≤ n := by
    intro s h
    cases s <;> simp only [within,frontier,position] at h ⊢ <;> omega
  refine ⟨_,?_,by simpa [frontier] using indices⟩
  have bounded := bound _ valid
  rw [count] at bounded
  simpa only [frontier,Nat.zero_add] using bounded

/-- A source prepare call or a successfully recorded synthetic skip classifies
    a model position. Dispatch and commit are different observations. -/
def classified : Event → Option Nat
  | .prepare i | .skip i => some i
  | _ => none

def covered (n : Nat) (s : State) := match s with
  | .skipping _ i | .skipFailed _ i => i
  | .done _ => n
  | _ => frontier s

private theorem end_fill_covered (n : Nat) (g : Group) (b : Bool) : covered n (endFill g b) = position g := by
  cases w : baWait g.flights.length <;> cases a : g.aborted <;> cases b <;> simp [endFill,w,a,covered,frontier]

private def Classification (n : Nat) (s : State) (out : State × List Event) : Prop :=
  covered n out.1 = covered n s + (out.2.filterMap classified).length ∧
  out.2.filterMap classified = (List.range (out.2.filterMap classified).length).map (covered n s + ·)

private theorem classification_step (n : Nat) (s : State) (t : Tick) (ok : within n s) :
    Classification n s (step n s t) := by
  cases s <;> simp only [within] at ok <;> simp only [step,beginPrepare]
  all_goals repeat' split
  all_goals simp only [Classification,end_fill_covered]
  all_goals simp_all [covered,frontier,position,classified,List.filterMap_cons,List.range_succ,Nat.add_assoc,baMore] <;> omega

theorem classified_range (n : Nat) (s : State) (ts : List Tick) (ok : within n s) :
    covered n (run n s ts).1 = covered n s + ((run n s ts).2.filterMap classified).length ∧
    (run n s ts).2.filterMap classified = (List.range ((run n s ts).2.filterMap classified).length).map (covered n s + ·) := by
  induction ts generalizing s with
  | nil => simp [run]
  | cons t ts ih =>
    have localStep := classification_step n s t ok
    unfold Classification at localStep
    obtain ⟨count,pre⟩ := localStep
    obtain ⟨total,post⟩ := ih (step n s t).1 (within_step n s t ok)
    simp only [run,List.filterMap_append,List.length_append]
    constructor
    · omega
    · rw [List.range_add,List.map_append,List.map_map]
      exact congrArg₂ List.append pre (by simpa only [count,Function.comp_def,Nat.add_assoc] using post)

/-- On either successful normal or drained-abort return, every input position
    appears exactly once as prepared or skipped. Exceptions only promise a prefix. -/
theorem completed_classification (n k : Nat) (ts : List Tick) (done : (run n (.choose 0) ts).1 = .done k) :
    (run n (.choose 0) ts).2.filterMap classified = List.range n := by
  obtain ⟨count,ids⟩ := classified_range n (.choose 0) ts (Nat.zero_le n)
  rw [done] at count
  simp only [covered,frontier,Nat.zero_add] at count
  rw [← count] at ids
  simpa [covered,frontier] using ids

private theorem unique_classification {events : List Event} (unique : (events.filterMap classified).Nodup)
    {a b : Event} {i : Nat} (ma : a ∈ events) (mb : b ∈ events)
    (ca : classified a = some i) (cb : classified b = some i) : a = b := by
  induction events with
  | nil => simp at ma
  | cons h tail ih =>
    cases ch : classified h with
    | none =>
      simp [ch] at unique
      rcases List.mem_cons.mp ma with rfl|ma
      · simp_all
      rcases List.mem_cons.mp mb with rfl|mb
      · simp_all
      exact ih unique ma mb
    | some k =>
      simp only [List.filterMap_cons,ch, List.nodup_cons] at unique
      rcases List.mem_cons.mp ma with headA|tailA <;> rcases List.mem_cons.mp mb with headB|tailB
      · exact headA.trans headB.symm
      · have eq : k = i := Option.some.inj (ch.symm.trans (headA ▸ ca))
        exact False.elim (unique.1 (eq ▸ List.mem_filterMap.mpr ⟨b,tailB,cb⟩))
      · have eq : k = i := Option.some.inj (ch.symm.trans (headB ▸ cb))
        exact False.elim (unique.1 (eq ▸ List.mem_filterMap.mpr ⟨a,tailA,ca⟩))
      · exact ih unique.2 tailA tailB

theorem prepared_never_reported_as_skipped (n i : Nat) (ts : List Tick)
    (entered : .prepare i ∈ (run n (.choose 0) ts).2) : .skip i ∉ (run n (.choose 0) ts).2 := by
  intro skipped
  have ids := (classified_range n (.choose 0) ts (Nat.zero_le n)).2
  simp [covered,frontier] at ids
  have unique : ((run n (.choose 0) ts).2.filterMap classified).Nodup := ids ▸ List.nodup_range
  have clash := unique_classification unique entered skipped (i := i) rfl rfl
  contradiction

structure Block where
  id : String
  name : String
  raw : String

structure PreparedInput (α : Type) where
  callId : String
  name : String
  args : α
  agent : Option Nat
  toolSet : Option Nat
  signal : Nat
  deriving BEq

/-- JSON.parse is an observed value or a thrown exception. Optional host
    objects and the abort signal use identity labels. -/
def inputOf (parse : String → Option α) (empty : α) (text : String → α)
    (agent tools : Option Nat) (signal : Nat) (b : Block) : PreparedInput α :=
  let args := if baHasRaw b.raw then (parse b.raw).getD (text b.raw) else empty
  ⟨b.id,b.name,args,agent,tools,signal⟩

private theorem prefix_lookup (xs : List α) (k : Nat) (h : k ≤ xs.length) :
    (List.range k).filterMap (fun i => xs[i]?) = xs.take k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : k < xs.length := by omega
    rw [List.range_succ,List.filterMap_append,ih (by omega),List.take_succ_eq_append_getElem hk]
    simp [hk]

/-- The exact arguments passed to prepare are an input-order prefix after
    planning, even when public IDs and tool names are reused. -/
theorem prepared_inputs_exact (blocks : List Block) (ts : List Tick)
    (parse : String → Option α) (empty : α) (text : String → α) (agent tools : Option Nat) (signal : Nat) :
    let planned := blocks.map (inputOf parse empty text agent tools signal)
    ∃ k ≤ blocks.length, (((run blocks.length (.choose 0) ts).2.filterMap prep).filterMap
      (fun i => planned[i]?)) = planned.take k := by
  dsimp only
  obtain ⟨k,le,ids⟩ := batch_prepares_prefix blocks.length ts
  exact ⟨k,le,ids ▸ prefix_lookup _ k (by simpa using le)⟩

def bodyIndices (ds : List Nat) (plan : Nat → Waterfall.Dispatch) :=
  ds.flatMap fun i => List.replicate (Waterfall.nativeCount (plan i)) i

private theorem bodies_sublist (ds : List Nat) (plan : Nat → Waterfall.Dispatch) : (bodyIndices ds plan).Sublist ds := by
  induction ds with
  | nil => simp [bodyIndices]
  | cons i rest ih =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Waterfall.native_count_le_one (plan i)) with zero|one
    · simpa [bodyIndices,zero] using ih.cons i
    · simpa [bodyIndices,one] using ih.cons_cons i

/-- Model block position, independent of public callId and tool name. Overlapping
    bodies may enter in any order. Effects inside the body have their own semantics. -/
theorem native_body_at_most_once_per_input (n : Nat) (ts : List Tick) (plan : Nat → Waterfall.Dispatch)
    (actual : List Nat) (order : actual.Perm (bodyIndices ((run n (.choose 0) ts).2.filterMap sent) plan)) :
    actual.Nodup ∧ ∀ i ∈ actual, i < n := by
  have dispatches := dispatches_from_preparations n (.choose 0) ts
  simp only [pending,List.nil_append] at dispatches
  obtain ⟨k,le,ids⟩ := batch_prepares_prefix n ts
  rw [ids] at dispatches
  have sub := (bodies_sublist _ plan).trans dispatches
  refine ⟨order.nodup_iff.mpr (List.nodup_range.sublist sub),?_⟩
  intro i hi
  exact Nat.lt_of_lt_of_le (List.mem_range.mp (sub.subset (order.mem_iff.mp hi))) le

/-- For a batch admitted by the public service, even the *public IDs* of the
    bodies that entered are unique, independently of completion order. -/
theorem public_batch_body_ids_unique (r : ExecutorEntry.Registry) (path : List Nat)
    (calls : List ExecutorEntry.Call) (p : ExecutorEntry.Instance)
    (admitted : ExecutorEntry.entry r path calls = some p)
    (ticks : List Tick) (plan : Nat → Waterfall.Dispatch) (actual : List (Fin calls.length))
    (order : (actual.map Fin.val).Perm
      (bodyIndices ((run calls.length (.choose 0) ticks).2.filterMap sent) plan)) :
    (actual.map fun i => (calls.get i).id).Nodup := by
  have positions := (native_body_at_most_once_per_input _ _ _ _ order).1
  have unique := ((ExecutorEntry.entry_iff ..).mp admitted).1
  apply List.Nodup.map _ (List.Nodup.of_map Fin.val positions)
  intro a b same
  apply Fin.ext
  have ha : a.val < (calls.map ExecutorEntry.Call.id).length := by simp
  have hb : b.val < (calls.map ExecutorEntry.Call.id).length := by simp
  exact (unique.getElem_inj_iff (hi := ha) (hj := hb)).mp (by simpa using same)

end HarnessSecurity.BatchAdmission
