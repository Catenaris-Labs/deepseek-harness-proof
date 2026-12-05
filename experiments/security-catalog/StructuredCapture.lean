import RestoredDispatch
import «StructuredCaptureProgram.types»

namespace HarnessSecurity.StructuredCapture
open Pure

/-- k denotes the identity of the JS execution object. Parent tokens form a
    separate identity space; public call IDs play no role in either lookup. -/
inductive Event (α : Type) where
  | submit (k : Nat) (value : α) (valid stepEmpty turnEmpty : Bool)
  | inner (k : Nat) (failed : Bool)
  | outer (token : Nat) (failed : Bool)
  deriving Repr

structure State (α : Type) where
  staged : List (Nat × α) := []
  pending : Option (Nat × α) := none
  captured : Option α := none

def lookup (k : Nat) : List (Nat × α) → Option α
  | [] => none
  | (j,v)::xs => if k = j then some v else lookup k xs

private theorem lookup_mem {k : Nat} {xs : List (Nat × α)} {v : α}
    (found : lookup k xs = some v) : (k,v) ∈ xs := by
  induction xs with
  | nil => simp [lookup] at found
  | cons x xs ih =>
    rcases x with ⟨j,w⟩
    by_cases h : k = j
    · simp [lookup,h] at found
      simp [h,found]
    · exact List.mem_cons_of_mem _ (ih (by simpa [lookup,h] using found))

def dropKey (s : State α) (k : Nat) : State α :=
  {s with staged := s.staged.filter (fun p => p.1 != k)}

def step (parent : Nat → Option Nat) (s : State α) : Event α → State α
  | .submit k v valid a b =>
    if valid && scReady a b then {s with staged := (k,v)::(dropKey s k).staged} else s
  | .inner k failed =>
    match lookup k s.staged with
    | none => s
    | some v =>
      let t := dropKey s k
      match scResult true true failed (parent k).isSome s.captured.isSome s.pending.isSome false with
      | "drop+capture" => {t with captured := some v}
      | "drop+pend" => {t with pending := (parent k).map (fun token => (token,v))}
      | "drop" => t
      | _ => s
  | .outer token failed =>
    match s.pending with
    | none => s
    | some (expected,v) =>
      match scResult false false failed false s.captured.isSome true (expected == token) with
      | "clear+capture" => {s with pending := none, captured := some v}
      | "clear" => {s with pending := none}
      | _ => s

def accepts (s : State α) := scAccepts s.staged.isEmpty s.pending.isSome s.captured.isSome

theorem accepts_iff (s : State α) :
    accepts s = true ↔ s.staged = [] ∧ s.pending = none ∧ s.captured = none := by
  simp [accepts,scAccepts]

private theorem inner_hit (p : Nat → Option Nat) (s : State α) (k : Nat) (v : α)
    (failed : Bool) (hit : lookup k s.staged = some v) :
    step p s (.inner k failed) =
      let t := dropKey s k
      if failed || s.captured.isSome then t else
      match p k with
      | none => {t with captured := some v}
      | some token => if s.pending.isSome then t else {t with pending := some (token,v)} := by
  cases failed <;> cases h : p k <;> cases c : s.captured <;> cases q : s.pending <;>
    simp [step,hit,scResult,h,c,q]

private theorem outer_hit (p : Nat → Option Nat) (s : State α) (token expected : Nat) (v : α)
    (failed : Bool) (hit : s.pending = some (expected,v)) :
    step p s (.outer token failed) =
      if expected = token then
        if failed || s.captured.isSome then {s with pending := none}
        else {s with pending := none, captured := some v}
      else s := by
  by_cases h : expected = token <;> cases failed <;> cases c : s.captured <;> simp [step,hit,scResult,h,c]

private theorem lookup_filter_key (xs : List (Nat × α)) (query removed : Nat) :
    lookup query (xs.filter (fun p => p.1 != removed)) =
      if query = removed then none else lookup query xs := by
  induction xs with
  | nil => simp [lookup]
  | cons x xs ih =>
    rcases x with ⟨j,v⟩
    by_cases a : j = removed <;> by_cases b : query = j <;> by_cases c : query = removed <;>
      simp_all [lookup]

theorem failed_inner_consumes_only_own_stage (p : Nat → Option Nat) (s : State α) (k : Nat) (v : α)
    (hit : lookup k s.staged = some v) :
    let t := step p s (.inner k true)
    t.captured = s.captured ∧ t.pending = s.pending ∧
      ∀ j, lookup j t.staged = if j = k then none else lookup j s.staged := by
  simp only [inner_hit p s k v true hit,Bool.true_or,ite_true,dropKey,true_and]
  exact fun j => lookup_filter_key _ j k

theorem matching_parent_settles (p : Nat → Option Nat) (s : State α) (token : Nat) (v : α)
    (waiting : s.pending = some (token,v)) (openCapture : s.captured = none) (failed : Bool) :
    let t := step p s (.outer token failed)
    t.pending = none ∧ t.captured = (if failed then none else some v) := by
  cases failed <;> simp [outer_hit p s token token v _ waiting,openCapture]

theorem unrelated_outer_unchanged (p : Nat → Option Nat) (s : State α) (token : Nat) (failed : Bool)
    (miss : s.pending.map Prod.fst ≠ some token) : step p s (.outer token failed) = s := by
  cases h : s.pending with
  | none => simp [step,h]
  | some pair =>
    rcases pair with ⟨expected,v⟩
    have diff : expected ≠ token := by simpa [h] using miss
    simp [outer_hit p s token expected v failed h,diff]

/-- Once a value has been committed, every finite continuation preserves it. -/
theorem captured_persists (p : Nat → Option Nat) (s : State α) (v : α) (h : s.captured = some v)
    (es : List (Event α)) : (es.foldl (step p) s).captured = some v := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih =>
    apply ih
    cases e with
    | submit k w ok a b => simp only [step]; split <;> exact h
    | inner k failed =>
      cases hit : lookup k s.staged with
      | none => simpa [step,hit] using h
      | some w => simp [inner_hit p s k w failed hit,h,dropKey]
    | outer token failed =>
      cases hit : s.pending with
      | none => simpa [step,hit] using h
      | some pair =>
        rcases pair with ⟨key,w⟩
        rw [outer_hit p s token key w failed hit]
        by_cases eq : key = token <;> simp [eq,h]

/-- These witnesses use reverse chronological order, so .cons_cons records the
    current outcome and .cons permits unrelated intervening operations. -/
def Staged (hist : List (Event α)) (k : Nat) (v : α) :=
  [.submit k v true true true].Sublist hist

def Pending (p : Nat → Option Nat) (hist : List (Event α)) (token : Nat) (v : α) :=
  ∃ k, p k = some token ∧ [.inner k false,.submit k v true true true].Sublist hist

inductive Origin (p : Nat → Option Nat) (hist : List (Event α)) (v : α) : Prop
  | direct (k) : p k = none → [.inner k false,.submit k v true true true].Sublist hist → Origin p hist v
  | nested (k token) : p k = some token →
      [.outer token false,.inner k false,.submit k v true true true].Sublist hist → Origin p hist v

private structure Evidence (p : Nat → Option Nat) (hist : List (Event α)) (s : State α) : Prop where
  stage : ∀ k v, (k,v) ∈ s.staged → Staged hist k v
  pend : ∀ token v, s.pending = some (token,v) → Pending p hist token v
  capture : ∀ v, s.captured = some v → Origin p hist v

private theorem weaken (p : Nat → Option Nat) (hist : List (Event α)) (s : State α)
    (ok : Evidence p hist s) (e : Event α) : Evidence p (e::hist) s := by
  constructor
  · exact fun k v h => (ok.stage k v h).cons _
  · intro token v h
    obtain ⟨k,parent,trace⟩ := ok.pend token v h
    exact ⟨k,parent,trace.cons _⟩
  · intro v h
    cases ok.capture v h with
    | direct k hp t => exact .direct k hp (t.cons _)
    | nested k token hp t => exact .nested k token hp (t.cons _)

private theorem drop_evidence (p : Nat → Option Nat) (hist : List (Event α)) (s : State α)
    (ok : Evidence p hist s) (k : Nat) : Evidence p hist (dropKey s k) := by
  exact ⟨fun j v h => ok.stage j v (List.mem_filter.mp h).1,ok.pend,ok.capture⟩

private theorem advance (p : Nat → Option Nat) (hist : List (Event α)) (s : State α)
    (ok : Evidence p hist s) (e : Event α) : Evidence p (e::hist) (step p s e) := by
  have keep := weaken p hist s ok e
  cases e with
  | submit k v valid a b =>
    simp only [step]
    split
    next yes =>
      obtain ⟨rfl,rfl,rfl⟩ : valid = true ∧ a = true ∧ b = true := by simpa [scReady,and_assoc] using yes
      refine ⟨?_,keep.pend,keep.capture⟩
      intro j w member
      rcases List.mem_cons.mp member with eq | tail
      · cases eq
        exact .cons_cons _ (List.nil_sublist _)
      · exact (drop_evidence p _ s keep k).stage j w tail
    next => exact keep
  | inner k failed =>
    cases hit : lookup k s.staged with
    | none => simpa [step,hit] using keep
    | some v =>
      rw [inner_hit p s k v failed hit]
      have old := drop_evidence p _ s keep k
      have staged := ok.stage k v (lookup_mem hit)
      cases failed with
      | true => simpa using old
      | false =>
        simp only [Bool.false_or]
        split
        next => exact old
        next =>
          cases hp : p k with
          | none =>
            refine ⟨old.stage,old.pend,?_⟩
            intro w eq
            cases eq
            exact .direct k hp (staged.cons_cons _)
          | some token =>
            dsimp only
            split
            next => exact old
            next =>
              refine ⟨old.stage,?_,old.capture⟩
              intro t w eq
              cases eq
              exact ⟨k,hp,staged.cons_cons _⟩
  | outer token failed =>
    cases hit : s.pending with
    | none => simpa [step,hit] using keep
    | some pair =>
      rcases pair with ⟨expected,v⟩
      rw [outer_hit p s token expected v failed hit]
      split
      next eq =>
        subst expected
        cases failed with
        | true => exact ⟨keep.stage,by simp,keep.capture⟩
        | false =>
          simp only [Bool.false_or]
          split
          next => exact ⟨keep.stage,by simp,keep.capture⟩
          next =>
            refine ⟨keep.stage,by simp,?_⟩
            intro w eq
            cases eq
            obtain ⟨k,hp,trace⟩ := ok.pend token v hit
            exact .nested k token hp (trace.cons_cons _)
      next => exact keep

/-- For a fresh attachment, each committed value is backed by a validated
    submission on the same execution and the required later result(s). -/
theorem capture_origin (p : Nat → Option Nat) (es : List (Event α)) (v : α)
    (commit : (es.foldl (step p) {}).captured = some v) : Origin p es.reverse v := by
  have inv (s : State α) (hist : List (Event α)) (ok : Evidence p hist s) :
      ∀ xs : List (Event α), Evidence p (xs.reverse ++ hist) (xs.foldl (step p) s) := by
    intro xs
    induction xs generalizing hist s with
    | nil => simpa using ok
    | cons e xs ih => simpa [List.reverse_cons] using ih _ _ (advance p hist s ok e)
  have start : Evidence p [] ({} : State α) := ⟨by simp,by simp,by simp⟩
  exact (by simpa using inv {} [] start es : Evidence p es.reverse _).capture v commit

/-- The activation's preexisting stop reason has already accounted for its
    session suffix and failure marker. This attachment is present. -/
def finish (s : State α) (stop : String) : String × Option α :=
  match scFinish true s.captured.isSome stop with
  | "captured" => (stop,s.captured)
  | "missing" => ("error",none)
  | _ => (stop,none)

theorem finish_value (s : State α) (stop : String) : (finish s stop).2 = s.captured := by
  cases h : s.captured with
  | none => by_cases done : stop = "completed" <;> simp [finish,scFinish,h,done]
  | some v => simp [finish,scFinish,h]

theorem completed_requires_capture (s : State α) (empty : s.captured = none) :
    finish s "completed" = ("error",none) := by simp [finish,scFinish,empty]

theorem reported_value_origin (p : Nat → Option Nat) (es : List (Event α)) (stop : String) (v : α)
    (published : (finish (es.foldl (step p) {}) stop).2 = some v) : Origin p es.reverse v :=
  capture_origin p es v (by simpa only [finish_value] using published)

theorem committed_blocks_continuation (p : Nat → Option Nat) (s : State α) (v : α)
    (committed : s.captured = some v) (later : List (Event α)) (gate name : String)
    (a : RestoredDispatch.Attempt) (st : Approval.Stages) (gs : List RestoredDispatch.Guard)
    (d : Waterfall.Dispatch)
    (installed : let t := later.foldl (step p) s
      RestoredDispatch.childGuard name t.captured.isSome t.pending.isSome ∈ gs) :
    RestoredDispatch.bodies gate a st gs d = 0 := by
  apply RestoredDispatch.child_final_state_blocks _ _ _ _ _ _ _ _ installed
  exact Or.inl (by simp [captured_persists p s v committed later])

end HarnessSecurity.StructuredCapture
