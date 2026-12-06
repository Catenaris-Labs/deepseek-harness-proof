import NestedCleanup

namespace HarnessSecurity.NestedCleanup

/-- Edges still available to enqueue. A group claims its epoch before
    consuming any, so each collection contributes at most one unit of work. -/
def credit (taken : List Nat) : List Setup → Nat
  | [] => 0
  | .collect p _ :: es => (if p ∈ taken then 0 else 1) + credit taken es
  | _ :: es => credit taken es

private theorem credit_split (es : List Setup) (p : Nat) (seen : List Nat) (fresh : p ∉ seen) :
    credit seen es = credit (p::seen) es + (children es p).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | collect q ref =>
      by_cases eq : q = p <;> by_cases h : q ∈ seen <;>
        simp_all [credit,children,List.reverse_cons,List.filterMap_append] <;> omega
    | _ => simpa [credit,children,List.reverse_cons,List.filterMap_append] using ih

def budget (es : List Setup) (s : Run) := s.pending.length + credit s.claimed es

private theorem progress (c : Catalog) (es : List Setup) (s : Run) (phase : s.phase = .running)
    (busy : s.pending ≠ []) : budget es (tick c es s .ok) < budget es s := by
  cases work : s.pending with
  | nil => contradiction
  | cons x xs =>
    cases x with
    | host => simp [budget,tick,phase,work,settle]
    | wrapper id =>
      by_cases seen : id ∈ s.claimed
      · simp [budget,tick,phase,work,seen,settle]
      · have eq := credit_split es id s.claimed seen
        cases kind : c.token id <;>
          simp [budget,tick,phase,work,seen,kind,settle] <;> omega

private def Covered (s : Run) (id : Nat) := id ∈ s.claimed ∨ .wrapper id ∈ s.pending

private theorem persists (c : Catalog) (es : List Setup) (s : Run) (run : s.phase = .running)
    (id : Nat) (h : Covered s id) : Covered (tick c es s .ok) id := by
  cases work : s.pending with
  | nil => simpa [tick,run,work] using h
  | cons x xs =>
    cases x with
    | host => simpa [Covered,tick,run,work,settle] using h
    | wrapper n =>
      by_cases seen : n ∈ s.claimed <;> cases kind : c.token n <;>
        simp_all [Covered,tick,settle] <;> grind

structure Complete (c : Catalog) (es : List Setup) (root : Nat) (s : Run) : Prop where
  running : s.phase = .running
  rootHeld : Covered s root
  groups : ∀ p ∈ s.claimed, c.token p = none → ∀ id, .collect p (.wrapper id) ∈ es → Covered s id
  leaves : ∀ p ∈ s.claimed, (c.token p).isSome = true → p ∈ s.released

private theorem complete_tick (c : Catalog) (es : List Setup) (root : Nat) (s : Run)
    (h : Complete c es root s) : Complete c es root (tick c es s .ok) := by
  have keep := persists c es s h.running
  have rootHeld := keep root h.rootHeld
  have inherited := fun p hp no id edge => keep id (h.groups p hp no id edge)
  cases work : s.pending with
  | nil => simpa [tick,h.running,work] using h
  | cons x xs =>
    cases x with
    | host =>
      simp only [tick,h.running,work] at rootHeld inherited ⊢
      exact ⟨rfl,rootHeld,inherited,h.leaves⟩
    | wrapper n =>
      by_cases seen : n ∈ s.claimed
      · simp only [tick,h.running,work,seen,ite_true] at rootHeld inherited ⊢
        exact ⟨rfl,rootHeld,inherited,h.leaves⟩
      · cases kind : c.token n with
        | none =>
          simp only [tick,h.running,work,seen,ite_false,kind] at rootHeld inherited ⊢
          refine ⟨rfl,rootHeld,?_,?_⟩
          · intro p hp no id edge
            rcases List.mem_cons.mp hp with eq | old
            · subst p
              exact Or.inr (List.mem_append_left _ ((edge_iff ..).mpr edge))
            · exact inherited p old no id edge
          · intro p hp isLeaf
            rcases List.mem_cons.mp hp with eq | old
            · subst p; simp [kind] at isLeaf
            · exact h.leaves p old isLeaf
        | some t =>
          simp only [tick,h.running,work,seen,ite_false,kind] at rootHeld inherited ⊢
          refine ⟨rfl,rootHeld,?_,?_⟩
          · intro p hp no id edge
            rcases List.mem_cons.mp hp with eq | old
            · subst p; simp [kind] at no
            · exact inherited p old no id edge
          · intro p hp isLeaf
            rcases List.mem_cons.mp hp with eq | old
            · exact List.mem_cons.mpr (.inl eq)
            · exact List.mem_cons_of_mem _ (h.leaves p old isLeaf)

private theorem normal_end (c : Catalog) (es : List Setup) (root : Nat) (n : Nat) (s : Run)
    (h : Complete c es root s) (enough : budget es s ≤ n) :
    let out := (List.replicate n Reply.ok).foldl (tick c es) s
    Complete c es root out ∧ out.pending = [] := by
  induction n generalizing s with
  | zero =>
    have empty : s.pending.length = 0 := by unfold budget at enough; omega
    exact ⟨h,List.length_eq_zero_iff.mp empty⟩
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons]
    by_cases idle : s.pending = []
    · simp only [tick,h.running,idle]
      have same : ∀ m, (List.replicate m Reply.ok).foldl (tick c es) s = s := by
        intro m
        induction m with
        | zero => rfl
        | succ j hj => simpa [List.replicate_succ,tick,h.running,idle] using hj
      rw [same n]
      exact ⟨h,idle⟩
    · have lt := progress c es s h.running idle
      exact ih _ (complete_tick c es root s h) (by omega)

private theorem all_reached (h : Complete c es root s) (done : s.pending = []) {x : Ref}
    (reach : Reach c es root x) : ∀ id, x = .wrapper id → id ∈ s.claimed := by
  have closed (id) (held : Covered s id) : id ∈ s.claimed := by simpa [Covered,done] using held
  induction reach with
  | start => intro id eq; cases eq; exact closed _ h.rootHeld
  | @follow p child prev group edge ih =>
    intro id eq
    subst child
    exact closed _ (h.groups p (ih p rfl) group id edge)

/-- For fresh wrappers and normal settlement of all callbacks, every collected
    edge can be enqueued at most once, even for duplicate references or cycles.
    The bound counts actual collect events and the single initial wrapper. -/
theorem normal_release_iff (c : Catalog) (es : List Setup) (root id : Nat) :
    let start : Run := ⟨[.wrapper root],[],[],.running⟩
    let out := execute c es root [] (List.replicate (budget es start) Reply.ok)
    out.pending = [] ∧ out.released.Nodup ∧
      (id ∈ out.released ↔ Reach c es root (.wrapper id) ∧ (c.token id).isSome = true) := by
  let start : Run := ⟨[.wrapper root],[],[],.running⟩
  have init : Complete c es root start := ⟨rfl,.inr (by simp [start]),by simp [start],by simp [start]⟩
  obtain ⟨h,done⟩ := normal_end c es root (budget es start) start init (Nat.le_refl _)
  have valid := execution_valid c es root [] (List.replicate (budget es start) Reply.ok)
  exact ⟨done,valid.once,fun member => ⟨(valid.released id member).1,(valid.released id member).2.2⟩,
    fun ⟨reach,leaf⟩ => h.leaves id (all_reached h done reach id rfl) leaf⟩

end HarnessSecurity.NestedCleanup
