import Proofs

namespace HarnessSecurity.ZipExport

structure Row where
  id : String
  parent : Option String
  createdAt : Int
  deriving DecidableEq, Repr

abbrev Order := Row → Row → Bool

private def belongs (k : String) (r : Row) := r.parent == some k

def children (order : Order) (rows : List Row) (k : String) : List String :=
  (((rows.filter (belongs k)).mergeSort order).map (·.id))

private def rest (rows : List Row) (k : String) := rows.filter (fun r => !(belongs k r))

private theorem split_count (order : Order) (rows : List Row) (k : String) :
    (children order rows k).length + (rest rows k).length = rows.length := by
  simp only [children,List.length_map,List.length_mergeSort,rest]
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    cases h : belongs k r <;> simp_all [List.filter] <;> omega

/-- The archive generator visits an ID at most once. Discarding the buckets
of expanded parents represents the same child lookups on a subsequent visit,
because that visit is skipped before consulting its bucket. -/
def walk (order : Order) (rows : List Row) (seen : List String) (queue : List String) : List String :=
  match queue with
  | [] => []
  | k::ks =>
    if k ∈ seen then walk order rows seen ks
    else k :: walk order (rest rows k) (k::seen) (children order rows k ++ ks)
termination_by queue.length + rows.length
decreasing_by
  · simp
  · have eq := split_count order rows k
    simp; omega

/-- Argument after URLSearchParams has been materialized as a record.
An absent flag and an explicitly empty flag are distinguishable. -/
def selection (id flag : Option String) (order : Order) (rows : List Row) : Option (List String) :=
  let key := id.getD ""
  let f := flag.getD ""
  if Pure.zipInvalidQuery id.isNone key flag.isSome f then none else
    some (if Pure.zipWithDescendants f then walk order rows [] [key] else [key])

theorem default_root_only (key : String) (valid : key ≠ "") (order : Order) (rows : List Row) :
    selection (some key) none order rows = some [key] ∧
    selection (some key) (some "false") order rows = some [key] := by
  simp [selection,Pure.zipInvalidQuery,Pure.zipWithDescendants,valid]

theorem children_iff_edge (o : Order) (rows : List Row) (k child : String) :
    child ∈ children o rows k ↔ ∃ r ∈ rows, r.parent = some k ∧ r.id = child := by
  simp [children,belongs,and_assoc]

private theorem children_rest (o : Order) (rows : List Row) (expanded k : String) :
    children o (rest rows expanded) k = if k = expanded then [] else children o rows k := by
  by_cases same : k = expanded
  · subst k; simp [children,rest,List.filter_filter,belongs]
  · have unchanged : (fun r : Row => (!belongs expanded r && belongs k r)) = belongs k := by
      funext r
      cases h : r.parent with
      | none => simp [belongs,h]
      | some p => by_cases e : p = k <;> simp_all [belongs]
    simp [same,children,rest,List.filter_filter,Bool.and_comm,unchanged]

def Closed (within : String → Prop) (rows : List Row) : Prop :=
  ∀ r ∈ rows, ∀ p, r.parent = some p → within p → within r.id

private theorem closed_rest {within : String → Prop} {rows : List Row} (h : Closed within rows) (k : String) :
    Closed within (rest rows k) := by
  intro r hr
  exact h r (List.mem_of_mem_filter hr)

theorem walk_stays_inside (order : Order) (rows : List Row) (seen queue : List String)
    (within : String → Prop) (closed : Closed within rows) (start : ∀ k ∈ queue, within k) :
    ∀ k ∈ walk order rows seen queue, within k := by
  induction rows, seen, queue using walk.induct order with
  | case1 => simp [walk]
  | case2 rows seen k ks old ih =>
    rw [walk,ite_eq_left old]
    exact ih closed (fun x hx => start x (List.mem_cons_of_mem _ hx))
  | case3 rows seen k ks fresh ih =>
    rw [walk,ite_eq_right fresh]
    intro x hx
    rcases List.mem_cons.mp hx with eq|later
    · exact eq ▸ start k (by simp)
    · apply ih (closed_rest closed _) _ x later
      intro child hc
      rcases List.mem_append.mp hc with edge|tail
      · obtain ⟨r,hr,hp,rfl⟩ := (children_iff_edge _ _ _ _).mp edge
        exact closed r hr k hp (start k (by simp))
      · exact start child (List.mem_cons_of_mem _ tail)

theorem walk_once (o : Order) (rows : List Row) (seen queue : List String) :
    (walk o rows seen queue).Nodup ∧ ∀ k ∈ walk o rows seen queue, k ∉ seen := by
  induction rows, seen, queue using walk.induct o with
  | case1 => simp [walk]
  | case2 rows seen k ks old ih => simpa only [walk,ite_eq_left old] using ih
  | case3 rows seen k ks fresh ih =>
    rw [walk,ite_eq_right fresh]
    obtain ⟨nd,disjoint⟩ := ih
    constructor
    · exact List.nodup_cons.mpr ⟨fun mem => disjoint k mem (by simp),nd⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|later
      · exact fresh
      · exact fun prior => disjoint x later (List.mem_cons_of_mem _ prior)

theorem walk_noninterference (o : Order) (rows alt : List Row) (seen queue : List String)
    (within : String → Prop) (closed : Closed within rows) (start : ∀ k ∈ queue, within k)
    (agree : ∀ k, within k → children o rows k = children o alt k) :
    walk o rows seen queue = walk o alt seen queue := by
  induction rows, seen, queue using walk.induct o generalizing alt with
  | case1 => simp [walk]
  | case2 rows seen k ks old ih =>
    rw [walk,ite_eq_left old]
    conv_rhs => rw [walk,ite_eq_left old]
    exact ih alt closed (fun x hx => start x (List.mem_cons_of_mem _ hx)) agree
  | case3 rows seen k ks fresh ih =>
    rw [walk,ite_eq_right fresh]
    conv_rhs => rw [walk,ite_eq_right fresh]
    have inside := start k (by simp)
    rw [← agree k inside]
    congr 1
    apply ih (rest alt k) (closed_rest closed _)
    · intro x hx
      rcases List.mem_append.mp hx with edge|tail
      · obtain ⟨r,hr,hp,rfl⟩ := (children_iff_edge _ _ _ _).mp edge
        exact closed r hr k hp inside
      · exact start x (List.mem_cons_of_mem _ tail)
    · intro x hx
      rw [children_rest,children_rest,agree x hx]

/-- Committed logical content for each flush/open/read observation. A
missing or failed descendant stops generation after the preceding prefix.
Failure here includes errors reported by the preceding flush or by close. -/
inductive Observation (α : Type) where
  | found (payload : α)
  | missing
  | failed
  deriving DecidableEq, Repr

structure LogPrefix (α : Type) where
  entries : List (String × α)
  reads : List String
  stopped : Bool
  deriving DecidableEq, Repr

def readLogs (read : String → Observation α) : List String → LogPrefix α
  | [] => ⟨[],[],false⟩
  | k::ks =>
    match read k with
    | .found data =>
      let tail := readLogs read ks
      ⟨(k,data)::tail.entries,k::tail.reads,tail.stopped⟩
    | _ => ⟨[],[k],true⟩

private theorem reads_agree (s t : String → Observation α) (ks : List String)
    (agree : ∀ k ∈ ks, s k = t k) : readLogs s ks = readLogs t ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have tail := ih (fun x hx => agree x (List.mem_cons_of_mem _ hx))
    simp only [readLogs,agree k (by simp),tail]

/-- Authorized root and successfully resolved lineage if requested. Reads at
the same ID denote the actual observation at its single visit in this export. -/
theorem log_export_noninterference (o : Order) (l r : List Row) (root : String) (desc : Bool)
    (s t : String → Observation α) (within : String → Prop) (initial : within root)
    (closed : Closed within l) (index : ∀ k, within k → children o l k = children o r k)
    (data : ∀ k, within k → s k = t k) :
    let plan := fun rows => if desc then walk o rows [] [root] else [root]
    readLogs s (plan l) = readLogs t (plan r) := by
  have start : ∀ k ∈ [root], within k := by simpa using initial
  cases desc
  · exact reads_agree _ _ _ (fun k hk => data k (start k hk))
  · dsimp
    rw [← walk_noninterference o l r [] [root] within closed start index]
    exact reads_agree _ _ _ (fun k hk => data k (walk_stays_inside _ _ _ _ within closed start k hk))

end HarnessSecurity.ZipExport
