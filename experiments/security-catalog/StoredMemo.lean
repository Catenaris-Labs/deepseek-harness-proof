import «StoredMemoProgram.types»

namespace HarnessSecurity.StoredMemo
open Pure

structure Snapshot (α : Type) where
  header : String
  status : String
  revision : String
  body : α
  deriving Repr, DecidableEq

@[ext] structure State (α : Type) where
  order : List String := []
  cache : String → Option (Snapshot α) := fun _ => none
  waiting : Nat → Option (String × Snapshot α) := fun _ => none

def replace [DecidableEq κ] (m : κ → β) (k : κ) (v : β) (x : κ) := if x = k then v else m x

def erase (s : State α) (key : String) : State α :=
  {s with order := s.order.filter (· != key), cache := replace s.cache key none}

/-- memoizeStoredLog trims oldest entries. A successful lookup only moves
    its captured object to the end of the Map, including after an await. -/
def put (s : State α) (key : String) (v : Snapshot α) (trim : Bool) : State α :=
  let order := (s.order.filter (· != key)) ++ [key]
  let removed := if trim then order.take (order.length - smLimit.toNat) else []
  {s with order := order.drop removed.length,
          cache := fun k => if k ∈ removed then none else replace s.cache key (some v) k}

inductive Action (α : Type)
  /-- Successful decoding/preparation, after the other validation gates.
      Publication copies the bound prepared header and events. -/
  | store (key : String) (v : Snapshot α)
  | invalidate (key : String)
  | current (key revision : String)
  | prepareHit (token : Nat) (key revision : String)
  | finish (token : Nat) (relatedOK : Bool)
  deriving Repr, DecidableEq

inductive Result (α : Type)
  | quiet
  | miss (key : String)
  | refused (key : String)
  | hit (key : String) (v : Snapshot α)
  deriving Repr, DecidableEq

def probe (s : State α) (key revision : String) (prepared : Bool) :=
  (s.cache key).filter fun v => if prepared then smPrepared v.status v.revision revision
    else smCurrent v.status v.revision revision

def step (s : State α) : Action α → State α × Result α
  | .store k v => if smWrong v.header k then (s,.refused k) else (put s k v true,.quiet)
  | .invalidate k => (erase s k,.quiet)
  | .current k rev => match probe s k rev false with
    | none => (s,.miss k)
    | some v => (put s k v false,.hit k v)
  | .prepareHit t k rev => match probe s k rev true with
    | none => (s,.miss k)
    | some v => ({s with waiting := replace s.waiting t (some (k,v))},.quiet)
  | .finish t ok => match s.waiting t with
    | none => (s,.quiet)
    | some (k,v) =>
      let next := {s with waiting := replace s.waiting t none}
      if ok then (put next k v false,.hit k v) else (erase next k,.refused k)

def run (s : State α) : List (Action α) → State α × List (Result α)
  | [] => (s,[])
  | a::as => let (next,v) := step s a
             let (last,vs) := run next as
             (last,v::vs)

def Invariant (P : String → Snapshot α → Prop) (s : State α) :=
  (∀ k v, s.cache k = some v → P k v) ∧
  (∀ t k v, s.waiting t = some (k,v) → P k v)

private theorem erased_inv {P : String → Snapshot α → Prop} (s : State α) (key : String) (hs : Invariant P s) : Invariant P (erase s key) := by
  refine ⟨?_,hs.2⟩
  intro k v hv
  by_cases h : k = key <;> simp_all [erase,replace]
  exact hs.1 k v hv

private theorem put_inv {P : String → Snapshot α → Prop} (s : State α) (key : String) (v : Snapshot α) (trim : Bool)
    (hs : Invariant P s) (h : P key v) : Invariant P (put s key v trim) := by
  refine ⟨?_,hs.2⟩
  intro k x found
  have prior := hs.1 k x
  by_cases same : k = key <;> simp_all [put,replace]

private theorem probe_from_cache (s : State α) (k rev : String) (p : Bool) (v : Snapshot α)
    (h : probe s k rev p = some v) : s.cache k = some v := by
  cases hv : s.cache k <;> simp_all [probe,Option.filter]

theorem step_invariant {P : String → Snapshot α → Prop} (s : State α) (a : Action α) (hs : Invariant P s)
    (inserted : ∀ k v, a = .store k v → v.header = k → P k v) :
    Invariant P (step s a).1 ∧ (∀ k v, (step s a).2 = .hit k v → P k v) := by
  cases a with
  | store k v =>
    cases h : smWrong v.header k <;> simp only [step,h,Bool.false_eq_true,ite_false,ite_true]
    · exact ⟨put_inv s k v true hs (inserted k v rfl (by simpa [smWrong] using h)),by simp⟩
    · exact ⟨hs,by simp⟩
  | invalidate k => exact ⟨erased_inv s k hs,by simp [step]⟩
  | current k rev =>
    cases h : probe s k rev false with
    | none => exact ⟨by simpa [step,h] using hs,by simp [step,h]⟩
    | some v =>
      have owner := hs.1 k v (probe_from_cache s k rev false v h)
      exact ⟨by simpa [step,h] using put_inv s k v false hs owner,by simp [step,h]; grind⟩
  | prepareHit t k rev =>
    cases h : probe s k rev true with
    | none => exact ⟨by simpa [step,h] using hs,by simp [step,h]⟩
    | some v =>
      simp only [step,h]
      refine ⟨⟨hs.1,?_⟩,by simp⟩
      intro token key x hx
      by_cases same : token = t
      · simp [replace,same] at hx; obtain ⟨rfl,rfl⟩ := hx
        exact hs.1 _ _ (probe_from_cache _ _ _ _ _ h)
      · exact hs.2 token key x (by simpa [replace,same] using hx)
  | finish t ok =>
    cases h : s.waiting t with
    | none => exact ⟨by simpa [step,h] using hs,by simp [step,h]⟩
    | some pair =>
      obtain ⟨k,v⟩ := pair
      have owner := hs.2 t k v h
      have next : Invariant P {s with waiting := replace s.waiting t none} := by
        refine ⟨hs.1,?_⟩
        intro token key x hx
        by_cases same : token = t <;> simp_all [replace]
        exact hs.2 token key x hx
      cases ok
      · exact ⟨by simpa [step,h] using erased_inv _ k next,by simp [step,h]⟩
      · exact ⟨by simpa [step,h] using put_inv _ k v false next owner,by simp [step,h]; grind⟩

theorem history_invariant {P : String → Snapshot α → Prop} (s : State α) (as : List (Action α)) (hs : Invariant P s)
    (inserted : ∀ k v, Action.store k v ∈ as → v.header = k → P k v) :
    Invariant P (run s as).1 ∧ ∀ k v, Result.hit k v ∈ (run s as).2 → P k v := by
  induction as generalizing s with
  | nil => exact ⟨hs,by simp [run]⟩
  | cons a as ih =>
    obtain ⟨next,first⟩ := step_invariant s a hs (fun k v eq => inserted k v (by simp [eq]))
    obtain ⟨last,later⟩ := ih _ next (fun k v mem => inserted k v (by simp [mem]))
    refine ⟨last,?_⟩
    intro k v member
    cases List.mem_cons.mp member with
    | inl h => exact first k v h.symm
    | inr h => exact later k v h

theorem initialized_owned (as : List (Action α)) :
    Invariant (fun k v => v.header = k) (run {} as).1 ∧
    ∀ k v, Result.hit k v ∈ (run {} as).2 → v.header = k :=
  history_invariant {} as (by simp [Invariant]) (fun _ _ _ h => h)

/-- Even when a historical validator yields and resumes after a replacement,
    the exact returned snapshot must originate in an earlier installation,
    under the requested key with a matching stored header. -/
theorem hit_origin (before : List (Action α)) (read : Action α) (key : String) (snap : Snapshot α)
    (hit : (step (run {} before).1 read).2 = .hit key snap) :
    Action.store key snap ∈ before ∧ snap.header = key := by
  let P (k : String) (v : Snapshot α) := Action.store k v ∈ before ∧ v.header = k
  have prior : Invariant P (run {} before).1 :=
    (history_invariant {} before (by simp [Invariant]) (fun _ _ mem h => ⟨mem,h⟩)).1
  have noInsert : ∀ k v, read = .store k v → v.header = k → P k v := by
    intro k v eq _
    subst read
    cases h : smWrong v.header k <;> simp [step,h] at hit
  exact (step_invariant _ read prior noInsert).2 key snap hit

theorem current_hit_iff (s : State α) (k rev : String) (v : Snapshot α) :
    (step s (.current k rev)).2 = .hit k v ↔
      s.cache k = some v ∧ v.status = "current" ∧ v.revision = rev := by
  cases h : s.cache k with
  | none => simp [step,probe,h]
  | some x =>
    by_cases ok : x.status = "current" ∧ x.revision = rev <;>
      simp [step,probe,h,smCurrent,Option.filter,ok] <;> grind

private theorem latest_retained (s : State α) (k : String) (v : Snapshot α) :
    (put s k v true).cache k = some v := by
  let old := s.order.filter (· != k)
  have free : k ∉ old := by simp [old]
  have fits : (old ++ [k]).length - smLimit.toNat ≤ old.length := by simp [smLimit]
  have retained : k ∉ (old ++ [k]).take ((old ++ [k]).length - smLimit.toNat) := by
    rw [List.take_append_of_le_length fits]
    exact fun mem => free (List.mem_of_mem_take mem)
  simpa [put,old,replace] using retained

/-- The first reread of an admitted current snapshot at the same revision
    preserves every event position even when inserting the snapshot evicted
    another session. This can take the output of the cold scanner directly. -/
theorem readback_after_decode (s : State (List α)) (key revision : String) (rows : List α) (pos : Nat) :
    let v : Snapshot (List α) := ⟨key,"current",revision,rows⟩
    let installed := (step s (.store key v)).1
    (probe installed key revision false).bind (fun snap => snap.body[pos]?) = rows[pos]? := by
  simp [step,smWrong,probe,latest_retained,smCurrent,Option.filter]

theorem invalidated_misses (s : State α) (k rev : String) :
    (step (step s (.invalidate k)).1 (.current k rev)).2 = .miss k := by
  simp [step,erase,replace,probe]

/-- publishStoredMigration uses the same request ID and preserves the prepared
    header and frozen event array. Its caller may hold the object across cache
    changes. Once the native publication succeeds, the bounded insert is exact. -/
theorem publish_returned (as : List (Action α)) (k rev : String) (v : Snapshot α)
    (returned : Result.hit k v ∈ (run {} as).2) (s : State α) :
    let published := {v with status := "current", revision := rev}
    step s (.store k published) = (put s k published true,.quiet) := by
  have owner := (initialized_owned as).2 k v returned
  simp [step,smWrong,owner]

def change (f : String → α → β) (k : String) (v : Snapshot α) : Snapshot β :=
  ⟨v.header,v.status,v.revision,f k v.body⟩

def applyState (f : String → α → β) (s : State α) : State β :=
  ⟨s.order,fun k => (s.cache k).map (change f k),
    fun t => (s.waiting t).map (fun (k,v) => (k,change f k v))⟩

def applyAction (f : String → α → β) : Action α → Action β
  | .store k v => .store k (change f k v)
  | .invalidate k => .invalidate k
  | .current k rev => .current k rev
  | .prepareHit t k rev => .prepareHit t k rev
  | .finish t ok => .finish t ok

def applyResult (f : String → α → β) : Result α → Result β
  | .quiet => .quiet
  | .miss k => .miss k
  | .refused k => .refused k
  | .hit k v => .hit k (change f k v)

private theorem put_change (f : String → α → β) (s : State α) (k : String) (v : Snapshot α) (trim : Bool) :
    put (applyState f s) k (change f k v) trim = applyState f (put s k v trim) := by
  apply State.ext
  · rfl
  · funext key
    by_cases eq : key = k <;> simp [put,applyState,replace,eq] <;> grind
  · rfl

private theorem erase_change (f : String → α → β) (s : State α) (k : String) :
    erase (applyState f s) k = applyState f (erase s k) := by
  apply State.ext
  · rfl
  · funext key; by_cases eq : key = k <;> simp [erase,applyState,replace,eq]
  · rfl

private theorem probe_change (f : String → α → β) (s : State α) (k rev : String) (p : Bool) :
    probe (applyState f s) k rev p = (probe s k rev p).map (change f k) := by
  cases h : s.cache k with
  | none => simp [probe,applyState,h]
  | some v =>
    cases p <;> simp [probe,applyState,h,Option.filter,change]

private theorem wait_change (f : String → α → β) (s : State α) (t : Nat)
    (v : Option (String × Snapshot α)) :
    {applyState f s with waiting := replace (applyState f s).waiting t (v.map (fun (k,x) => (k,change f k x)))} =
    applyState f {s with waiting := replace s.waiting t v} := by
  apply State.ext
  · rfl
  · rfl
  · funext token; by_cases h : token = t <;> simp [applyState,replace,h]

theorem step_change (f : String → α → β) (s : State α) (a : Action α) :
    step (applyState f s) (applyAction f a) =
      (applyState f (step s a).1,applyResult f (step s a).2) := by
  cases a with
  | store k v =>
    have header : (change f k v).header = v.header := rfl
    cases h : smWrong v.header k <;> simp [step,applyAction,header,h,applyResult,put_change]
  | invalidate k => simp [step,applyAction,applyResult,erase_change]
  | current k rev => cases h : probe s k rev false <;> simp [step,applyAction,probe_change,h,put_change,applyResult]
  | prepareHit t k rev =>
    cases h : probe s k rev true with
    | none => simp [step,applyAction,probe_change,h,applyResult]
    | some v => simpa [step,applyAction,probe_change,h,applyResult] using wait_change f s t (some (k,v))
  | finish t ok =>
    cases h : s.waiting t with
    | none => simp [step,applyAction,applyState,h,applyResult]
    | some pair =>
      obtain ⟨k,v⟩ := pair
      have waited := wait_change f s t none
      have captured : (applyState f s).waiting t = some (k,change f k v) := by simp [applyState,h]
      cases ok <;> simp [step,applyAction,captured,h,applyResult] at waited ⊢
      · rw [waited,erase_change]
      · rw [waited,put_change]

theorem run_change (f : String → α → β) (s : State α) (as : List (Action α)) :
    run (applyState f s) (as.map (applyAction f)) =
      (applyState f (run s as).1,(run s as).2.map (applyResult f)) := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih => simp [run,step_change,ih]

def visible (viewer : String) : Result α → Bool
  | .quiet => false
  | .miss k | .refused k | .hit k _ => k == viewer

def redact (viewer : String) (blank : α) (k : String) (body : α) := if k = viewer then body else blank

private theorem visible_redaction (viewer : String) (blank : α) (rs : List (Result α)) :
    (rs.map (applyResult (redact viewer blank))).filter (visible viewer) = rs.filter (visible viewer) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | quiet => simpa [applyResult,visible] using ih
    | miss k | refused k => by_cases h : k = viewer <;> simp [applyResult,visible,h,ih]
    | hit k v => cases v; by_cases h : k = viewer <;> simp [applyResult,visible,h,redact,change,ih]

/-- Arbitrary changes to other sessions' stored payloads leave the viewer's
    hit/miss/refusal trace and the full payload of each returned hit unchanged,
    at the same keys, headers, revisions, control outcomes and interleaving. -/
theorem session_noninterference (viewer : String) (blank : α) (s t : State α) (xs ys : List (Action α))
    (initial : applyState (redact viewer blank) s = applyState (redact viewer blank) t)
    (inputs : xs.map (applyAction (redact viewer blank)) = ys.map (applyAction (redact viewer blank))) :
    (run s xs).2.filter (visible viewer) = (run t ys).2.filter (visible viewer) := by
  have agree := congrArg Prod.snd (run_change (redact viewer blank) s xs)
  rw [initial,inputs,run_change] at agree
  exact (visible_redaction viewer blank _).symm.trans
    ((congrArg (List.filter (visible viewer)) agree.symm).trans (visible_redaction viewer blank _))

end HarnessSecurity.StoredMemo
