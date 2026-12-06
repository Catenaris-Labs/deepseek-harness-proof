namespace HarnessSecurity.BranchSemantics

/-- An atom is one source observation, with a possibly stateful or failing read.
    A guard is interpreted at a boolean test site (JS truthiness). -/
inductive Guard
  | atom (name : String)
  | lit (b : Bool)
  | neg (x : Guard)
  | both (x y : Guard)
  | either (x y : Guard)
  | choose (c yes no : Guard)
  deriving Repr

abbrev Read (S : Type) := String → S → S × Option Bool

def resume (result : S × Option Bool) (yes no : S → S × Option α) : S × Option α :=
  match result with
  | (s,none) => (s,none)
  | (s,some true) => yes s
  | (s,some false) => no s

def Guard.eval (read : Read S) : Guard → S → S × Option Bool
  | .atom k, s => read k s
  | .lit b, s => (s,some b)
  | .neg x, s => resume (x.eval read s) (fun t => (t,some false)) (fun t => (t,some true))
  | .both x y, s => resume (x.eval read s) (y.eval read) (fun t => (t,some false))
  | .either x y, s => resume (x.eval read s) (fun t => (t,some true)) (y.eval read)
  | .choose c x y, s => resume (c.eval read s) (x.eval read) (y.eval read)

inductive Source (α : Type)
  | ret (value : α)
  | branch (g : Guard) (yes no : Source α)
  deriving Repr

def Source.eval (read : Read S) : Source α → S → S × Option α
  | .ret a, s => (s,some a)
  | .branch g yes no, s => resume (g.eval read s) (yes.eval read) (no.eval read)

inductive Tree (α : Type)
  | ret (value : α)
  | test (atom : String) (yes no : Tree α)
  deriving Repr

def Tree.eval (read : Read S) : Tree α → S → S × Option α
  | .ret a, s => (s,some a)
  | .test k yes no, s => resume (read k s) (yes.eval read) (no.eval read)

def Guard.compile : Guard → Tree α → Tree α → Tree α
  | .atom k, yes, no => .test k yes no
  | .lit b, yes, no => if b then yes else no
  | .neg x, yes, no => x.compile no yes
  | .both x y, yes, no => x.compile (y.compile yes no) no
  | .either x y, yes, no => x.compile yes (y.compile yes no)
  | .choose c x y, yes, no => c.compile (x.compile yes no) (y.compile yes no)

private theorem guard_compile (g : Guard) (read : Read S) (s : S) (yes no : Tree α) :
    (g.compile yes no).eval read s = resume (g.eval read s) (yes.eval read) (no.eval read) := by
  induction g generalizing yes no s with
  | atom => rfl
  | lit b => cases b <;> rfl
  | neg x ih =>
    simp only [Guard.compile,Guard.eval,ih]
    rcases h : x.eval read s with ⟨t,_ | b⟩
    · rfl
    · cases b <;> rfl
  | both x y hx hy | either x y hx hy =>
    simp only [Guard.compile,Guard.eval,hx]
    rcases h : x.eval read s with ⟨t,_ | b⟩
    · rfl
    · cases b <;> simp [resume,hy]
  | choose c x y hc hx hy =>
    simp only [Guard.compile,Guard.eval,hc]
    rcases h : c.eval read s with ⟨t,_ | b⟩
    · rfl
    · cases b <;> simp [resume,hx,hy]

def Source.compile : Source α → Tree α
  | .ret a => .ret a
  | .branch g yes no => g.compile yes.compile no.compile

/-- For any initial state and atom reader, preserve the result, final state
    and failure. A reader may log each attempted access before returning. -/
theorem compile_correct (p : Source α) (read : Read S) (s : S) :
    p.compile.eval read s = p.eval read s := by
  induction p generalizing s with
  | ret => rfl
  | branch g yes no hy hn =>
    simp only [Source.compile,Source.eval,guard_compile]
    rcases h : g.eval read s with ⟨t,_ | b⟩
    · rfl
    · cases b <;> simp [resume,hy,hn]

abbrev Reads := List (String × Bool)

/-- Store successful observations in reverse order. An access that throws
    preserves the external reader's updated state and cannot reach a leaf. -/
def logged (read : Read S) : Read (Reads × S) := fun k (past,s) =>
  let (next,answer) := read k s
  ((answer.elim past (fun b => (k,b) :: past),next),answer)

def Tree.paths [DecidableEq α] (value : α) : Tree α → List Reads
  | .ret a => if a = value then [[]] else []
  | .test k yes no =>
    (yes.paths value).map ((k,true) :: ·) ++ (no.paths value).map ((k,false) :: ·)

theorem successful_reads [DecidableEq α] (tree : Tree α) (read : Read S) (past seen : Reads)
    (s finalState : S) (v : α)
    (done_ : tree.eval (logged read) (past,s) = ((seen,finalState),some v)) :
    ∃ path ∈ tree.paths v, seen = path.reverse ++ past := by
  induction tree generalizing past s with
  | ret a =>
    simp [Tree.eval] at done_
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := done_
    exact ⟨[],by simp [Tree.paths],by simp⟩
  | test k yes no hy hn =>
    rcases access : read k s with ⟨next,_ | b⟩
    · simp [Tree.eval,logged,access,resume] at done_
    · cases b with
      | true =>
        obtain ⟨path,member,eq⟩ := hy ((k,true)::past) next
          (by simpa [Tree.eval,logged,access,resume] using done_)
        exact ⟨(k,true)::path,List.mem_append_left _ (List.mem_map.mpr ⟨path,member,rfl⟩),by simpa using eq⟩
      | false =>
        obtain ⟨path,member,eq⟩ := hn ((k,false)::past) next
          (by simpa [Tree.eval,logged,access,resume] using done_)
        exact ⟨(k,false)::path,List.mem_append_right _ (List.mem_map.mpr ⟨path,member,rfl⟩),by simpa using eq⟩

def pureRead (f : String → Bool) : Read Unit := fun key s => (s,some (f key))

end HarnessSecurity.BranchSemantics
