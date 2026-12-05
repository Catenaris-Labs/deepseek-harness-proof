import ScopedRegistration
import ExecutorEntry
import «ScopeLineageProgram.types»

namespace HarnessSecurity.ScopeLineage

abbrev Parents := Nat → Option Nat

/-- Finite trace of the unbounded source loop, in nearest-first order. -/
inductive Walk (p : Parents) : Option Nat → List Nat → Prop where
  | root : Walk p none []
  | next {x xs} : Walk p (p x) xs → Walk p (some x) (x::xs)

def walk (p : Parents) : Nat → Option Nat → Option (List Nat)
  | _, none => some []
  | 0, some _ => none
  | n+1, some k => (walk p n (p k)).map (k :: ·)

private theorem bounded (p : Parents) (n : Nat) (key : Option Nat) (xs : List Nat) :
    walk p n key = some xs ↔ Walk p key xs ∧ xs.length ≤ n := by
  induction n generalizing key xs with
  | zero =>
    cases key with
    | none => cases xs <;> simp [walk,Walk.root]
    | some k =>
      constructor
      · simp [walk]
      · rintro ⟨h,len⟩; cases h; simp at len
  | succ n ih =>
    cases key with
    | none =>
      constructor
      · intro h; simp [walk] at h; subst xs; exact ⟨.root,by simp⟩
      · rintro ⟨w,_⟩; cases w; rfl
    | some k =>
      constructor
      · intro h
        cases next : walk p n (p k) with
        | none => simp [walk,next] at h
        | some tail =>
          simp [walk,next] at h; subst xs
          obtain ⟨w,len⟩ := (ih ..).mp next
          exact ⟨.next w,by simpa using len⟩
      · rintro ⟨w,len⟩; cases w with
        | next t => simp [walk,(ih ..).mpr ⟨t,by simpa using len⟩]

theorem walk_exact (p : Parents) (key : Option Nat) (xs : List Nat) :
    Walk p key xs ↔ ∃ fuel, walk p fuel key = some xs := by
  exact ⟨fun h=>⟨xs.length,(bounded ..).mpr ⟨h,le_rfl⟩⟩,fun ⟨_,h⟩=>((bounded ..).mp h).1⟩

private theorem unique {p : Parents} {key : Option Nat} {a b : List Nat}
    (w : Walk p key a) (v : Walk p key b) : a = b := by
  induction w generalizing b with
  | root => cases v; rfl
  | next _ ih => cases v with | next t => simp [ih t]

private theorem suffix {p : Parents} {key : Option Nat} {xs : List Nat} (w : Walk p key xs)
    (n : Nat) (mem : n ∈ xs) : ∃ ys, Walk p (some n) ys ∧ ys.length ≤ xs.length := by
  induction w with
  | root => simp at mem
  | @next x xs tail ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,.next tail,le_rfl⟩
    · obtain ⟨ys,t,len⟩ := ih later; exact ⟨ys,t,by simp; omega⟩

theorem chain_no_repeated_scope {p : Parents} {key : Option Nat} {xs : List Nat} (w : Walk p key xs) :
    xs.Nodup := by
  induction w with
  | root => simp
  | @next x xs tail ih =>
    apply List.nodup_cons.mpr; refine ⟨?_,ih⟩
    intro h
    obtain ⟨ys,t,len⟩ := suffix tail x h
    have eq := unique t (.next tail)
    simp [eq] at len

def replace (p : Parents) (key parent : Nat) : Parents := fun k => if k = key then some parent else p k

private theorem unchanged {p : Parents} {start : Option Nat} {xs : List Nat} (w : Walk p start xs)
    (key parent : Nat) (unrelated : key ∉ xs) : Walk (replace p key parent) start xs := by
  induction w with
  | root => exact .root
  | @next k ks tail ih =>
    have diff : k ≠ key := by intro eq; simp [eq] at unrelated
    apply Walk.next
    simpa [replace,diff] using ih (fun h=>unrelated (List.mem_cons_of_mem _ h))

def Total (p : Parents) := ∀ start, ∃ xs, Walk p start xs

theorem accepted_link_terminates (p : Parents) (ok : Total p) (key parent : Nat)
    (path : List Nat) (checked : Walk p (some parent) path) (clear : key ∉ path) :
    Total (replace p key parent) := by
  intro start
  obtain ⟨xs,w⟩ := ok start
  induction w with
  | root => exact ⟨[],.root⟩
  | @next x xs _ ih =>
    by_cases same : x = key
    · subst x
      exact ⟨key::path,.next (by simpa [replace] using unchanged checked key parent clear)⟩
    · obtain ⟨ys,t⟩ := ih
      exact ⟨x::ys,.next (by simpa [replace,same] using t)⟩

structure State where
  parents : Parents
  handles : Nat → Option Nat

def empty : State := ⟨fun _=>none,fun _=>none⟩
inductive Change | bind (key parent : Nat) | rebind (handle parent : Nat) deriving Repr, DecidableEq

/-- The second argument is the position of the operation. A successful initial
    bind returns one closure for this key. Rebinding uses a previously returned
    closure, including when the same parent was requested again. -/
def requested (s : State) (op : Change) : Option (Nat × Nat) :=
  match op with
  | .bind key parent => if Pure.slExisting (s.parents key).isSome then none else some (key,parent)
  | .rebind h parent => (s.handles h).map (·,parent)

def change (fuel index : Nat) (s : State) (op : Change) : State :=
  match requested s op with
  | none => s
  | some (key,parent) =>
    match walk s.parents fuel (some parent) with
    | none => s
    | some xs => if xs.any (fun x=>Pure.slCycle (x == key)) then s else
      {parents := replace s.parents key parent, handles := match op with
       | .bind .. => fun i => if i = index then some key else s.handles i
       | .rebind .. => s.handles}

theorem change_terminates (fuel index : Nat) (s : State) (op : Change) (ok : Total s.parents) :
    Total (change fuel index s op).parents := by
  unfold change
  split <;> try exact ok
  split <;> try exact ok
  split <;> try exact ok
  apply accepted_link_terminates _ ok
  · exact ((bounded ..).mp ‹walk _ _ _ = some _›).1
  · simp_all [Pure.slCycle]

def run (fuel : Nat) : Nat → State → List Change → State
  | _,s,[] => s
  | i,s,c::cs => run fuel (i+1) (change fuel i s c) cs

theorem histories_terminate (fuel i : Nat) (s : State) (edits : List Change) (ok : Total s.parents) :
    Total (run fuel i s edits).parents := by
  induction edits generalizing i s with
  | nil => exact ok
  | cons c cs ih => exact ih _ _ (change_terminates _ _ _ _ ok)

abbrev Valid := {s : State // Total s.parents}

/-- No externally chosen traversal bound is needed for the source operation.
    The unique complete path supplies a sufficient executable depth. -/
noncomputable def depth (s : Valid) (op : Change) : Nat :=
  match requested s.val op with
  | none => 0
  | some (_,parent) => (Classical.choose (s.property (some parent))).length

noncomputable def step (i : Nat) (s : Valid) (op : Change) : Valid :=
  ⟨change (depth s op) i s.val op,change_terminates _ _ _ _ s.property⟩

theorem sufficient_depth (s : Valid) (i fuel : Nat) (op : Change) (enough : depth s op ≤ fuel) :
    change fuel i s.val op = (step i s op).val := by
  cases req : requested s.val op with
  | none => simp [step,change,req]
  | some pair =>
    rcases pair with ⟨k,parent⟩
    let xs := Classical.choose (s.property (some parent))
    have w : Walk s.val.parents (some parent) xs := Classical.choose_spec _
    have n : depth s op = xs.length := by simp [depth,req,xs]
    have a := (bounded _ fuel _ xs).mpr ⟨w,by omega⟩
    have b := (bounded _ (depth s op) _ xs).mpr ⟨w,by omega⟩
    simp [step,change,req,a,b]

noncomputable def replay : Nat → Valid → List Change → Valid
  | _,s,[] => s
  | i,s,c::cs => replay (i+1) (step i s c) cs

noncomputable def needed : Nat → Valid → List Change → Nat
  | _,_,[] => 0
  | i,s,c::cs => max (depth s c) (needed (i+1) (step i s c) cs)

theorem replay_exact (edits : List Change) (s : Valid) (i fuel : Nat) (enough : needed i s edits ≤ fuel) :
    run fuel i s.val edits = (replay i s edits).val := by
  induction edits generalizing i s with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨one,rest⟩ := max_le_iff.mp enough
    simp only [run,replay,sufficient_depth _ _ _ _ one]
    exact ih _ _ rest

def initial : Valid := ⟨empty,by
  intro start
  cases start with
  | none => exact ⟨[],.root⟩
  | some k => exact ⟨[k],.next .root⟩⟩

/-- Actual finite chain of scope keys, with only materialized tools layers
    kept, as in chainLayers. The caller supplies per-layer state. -/
def layersOf (path : List Nat) (layer : Nat → Option (List ToolScope.Filter)) : ScopedRegistration.Chain :=
  path.reverse.filterMap fun k => (layer k).map (k,·)

theorem inherited_member (path : List Nat) (layer : Nat → Option (List ToolScope.Filter))
    (item : Nat × List ToolScope.Filter) (mem : item ∈ layersOf path layer) :
    item.1 ∈ path ∧ layer item.1 = some item.2 := by
  obtain ⟨k,h,hit⟩ := List.mem_filterMap.mp mem
  cases l : layer k with
  | none => simp [l] at hit
  | some fs => simp [l] at hit; subst item; exact ⟨by simpa using h,l⟩

/-- A child with a currently retained parent-generation edge sees only scopes
    on the actual chain returned by walking the accepted bind/rebind history. -/
theorem acquired_from_scope_history (bindings : List Change)
    (group tool : String) (input : DelegationPreset.Input) (checks : DelegationPreset.Checks)
    (selection : DelegationPreset.stock group tool input checks = some .inherit)
    (child g : Nat) (linked : (replay 0 initial bindings).val.parents child = some g)
    (present : Nat → Bool) (retained : present g = true)
    (path : List Nat) (walked : Walk (replay 0 initial bindings).val.parents (some g) path)
    (filtersAt : Nat → Option (List ToolScope.Filter)) (filters : List ToolScope.Filter)
    (scopeFor : Nat → Option Nat) (edits : List ScopedRegistration.Edit)
    (closed aborted : Bool) (reader : Nat) (rows admitted : List StepAdmission.Candidate) (c : StepAdmission.Candidate)
    (ready : StepAdmission.resolve aborted rows = some admitted)
    (used : c ∈ StepAdmission.view closed child reader
      (fun key => (ScopedRegistration.lookup scopeFor edits (layersOf path filtersAt) child filters key).map (·.definition)) admitted) :
    Walk (replay 0 initial bindings).val.parents (some child) (child::path) ∧ (child::path).Nodup ∧
    input = .omitted ∧ reader = child ∧ ∃ i v, edits[i]? = some (.install v) ∧ v.name = c.name ∧
      v.checks.accepts = true ∧ c.identity = ⟨v.entry.definition,some i⟩ ∧
      (scopeFor v.context = none ∨ ∃ k ∈ child::path, scopeFor v.context = some k) := by
  have w : Walk _ (some child) (child::path) := .next (linked ▸ walked)
  have edge := (DelegationPreset.joined_exact (some g) present false true g).mpr ⟨rfl,retained,rfl,rfl⟩
  obtain ⟨inp,_,_,_,_,owner,_,_,_,i,v,install,name,valid,identity,site⟩ :=
    ScopedRegistration.stock_acquired_registration _ _ _ _ selection _ _ _ _ _ _ edge _ edits
      (fun _=>layersOf path filtersAt) filters _ _ _ _ _ _ ready used
  refine ⟨w,chain_no_repeated_scope w,inp,owner,i,v,install,name,valid,identity,?_⟩
  rcases site with localSite | global | ⟨item,belongs,tag⟩
  · exact .inr ⟨child,by simp,localSite⟩
  · exact .inl global
  · exact .inr ⟨item.1,List.mem_cons_of_mem _ (inherited_member _ _ _ belongs).1,tag⟩

private def hasDepth (s : State) (fuel : Nat) (op : Change) : Bool :=
  match requested s op with
  | none => true
  | some (_,p) => (walk s.parents fuel (some p)).isSome

def covers (fuel : Nat) : Nat → State → List Change → Bool
  | _,_,[] => true
  | i,s,c::cs => hasDepth s fuel c && covers fuel (i+1) (change fuel i s c) cs

/-- Finite differential fixtures check this computable certificate as well as
    outputs. A passing certificate relates their run to the full source loop. -/
theorem certified_replay (s : Valid) (edits : List Change) (i fuel : Nat)
    (checked : covers fuel i s.val edits = true) :
    run fuel i s.val edits = (replay i s edits).val := by
  induction edits generalizing i s with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp checked
    have enough : depth s c ≤ fuel := by
      cases rq : requested s.val c with
      | none => simp [depth,rq]
      | some pair =>
        rcases pair with ⟨k,p⟩
        cases h : walk s.val.parents fuel (some p) with
        | none => simp [hasDepth,rq,h] at first
        | some xs =>
          obtain ⟨w,len⟩ := (bounded ..).mp h
          have e := unique (Classical.choose_spec (s.property (some p))) w
          simpa [depth,rq,e] using len
    have eq := sufficient_depth s i fuel c enough
    rw [eq] at rest
    simpa [run,replay,eq] using ih (step i s c) (i+1) rest

private theorem change_handle (s : State) (op : Change) (fuel index handle k : Nat)
    (seen : (change fuel index s op).handles handle = some k) :
    s.handles handle = some k ∨ ∃ parent, op = .bind k parent ∧ handle = index ∧ s.parents k = none := by
  cases op with
  | rebind h parent =>
    unfold change at seen
    split at seen <;> try exact .inl seen
    split at seen <;> try exact .inl seen
    split at seen <;> exact .inl seen
  | bind key parent =>
    cases prev : s.parents key with
    | some p => exact .inl (by simpa [change,requested,prev,Pure.slExisting] using seen)
    | none =>
      simp only [change,requested,prev,Pure.slExisting,Option.isSome_none,Bool.false_eq_true,ite_false] at seen
      split at seen <;> try exact .inl seen
      split at seen <;> try exact .inl seen
      by_cases eq : handle = index
      · simp [eq] at seen; subst k
        exact .inr ⟨_,rfl,eq,prev⟩
      · exact .inl (by simpa [eq] using seen)

theorem binding_handle_origin (fuel i : Nat) (s : State) (edits : List Change) (h k : Nat)
    (seen : (run fuel i s edits).handles h = some k) :
    s.handles h = some k ∨ ∃ j p, edits[j]? = some (.bind k p) ∧ h = i+j := by
  induction edits generalizing i s with
  | nil => exact .inl seen
  | cons c cs ih =>
    obtain now | ⟨j,p,hit,atPos⟩ := ih (i+1) (change fuel i s c) seen
    · obtain old | ⟨p,rfl,atPos,_⟩ := change_handle _ _ _ _ _ _ now
      · exact .inl old
      · exact .inr ⟨0,p,by simp,by omega⟩
    · exact .inr ⟨j+1,p,by simpa using hit,by omega⟩

/-- The same unforgeable-by-rebind property holds without a user-supplied
    traversal depth. A returned handle always names the key of its original
    bind operation on this history. -/
theorem source_handle_origin (edits : List Change) (h k : Nat)
    (live : (replay 0 initial edits).val.handles h = some k) :
    ∃ p, edits[h]? = some (.bind k p) := by
  have eq := replay_exact edits initial 0 (needed 0 initial edits) le_rfl
  rw [←eq] at live
  obtain never | ⟨j,p,atPos,pos⟩ := binding_handle_origin _ _ _ _ _ _ live
  · contradiction
  · exact ⟨p,by simpa [pos] using atPos⟩

/-- Every effective parent write is either the initial bind to an unbound
    key or the rebind closure for precisely that key. The proposed parent
    chain was complete and did not already contain the child. -/
theorem parent_change_authority (s : Valid) (i : Nat) (op : Change) (child parent : Nat)
    (was : s.val.parents child ≠ some parent) (now : (step i s op).val.parents child = some parent) :
    ((op = .bind child parent ∧ s.val.parents child = none) ∨
      ∃ h, op = .rebind h parent ∧ s.val.handles h = some child) ∧
    ∃ path, Walk s.val.parents (some parent) path ∧ child ∉ path := by
  let fuel := depth s op
  change (change fuel i s.val op).parents child = some parent at now
  cases req : requested s.val op with
  | none => exact False.elim (was (by simpa [change,req] using now))
  | some pair =>
    rcases pair with ⟨k,p⟩
    cases walked : walk s.val.parents fuel (some p) with
    | none => exact False.elim (was (by simpa [change,req,walked] using now))
    | some path =>
      by_cases cycle : path.any (fun x=>Pure.slCycle (x == k)) = true
      · exact False.elim (was (by simpa [change,req,walked,cycle] using now))
      · have wrote : replace s.val.parents k p child = some parent := by simpa [change,req,walked,cycle] using now
        by_cases isKey : child = k
        · subst k
          have eq : p = parent := by simpa [replace] using wrote
          subst p
          refine ⟨?_,path,((bounded ..).mp walked).1,by simpa [Pure.slCycle] using cycle⟩
          cases op with
          | bind a b =>
            cases prev : s.val.parents a <;> simp [requested,prev,Pure.slExisting] at req
            obtain ⟨rfl,rfl⟩ := req
            exact .inl ⟨rfl,prev⟩
          | rebind h b =>
            cases get : s.val.handles h <;> simp [requested,get] at req
            obtain ⟨rfl,rfl⟩ := req
            exact .inr ⟨h,rfl,get⟩
        · exact False.elim (was (by simpa [replace,isKey] using wrote))

/-- Every surviving edge can name an earlier action that installed it, even
    after any number of unrelated or rejected edits. -/
theorem replay_edge_origin (history : List Change) (s : Valid) (i child parent : Nat)
    (now : (replay i s history).val.parents child = some parent) :
    s.val.parents child = some parent ∨ ∃ pre op post,
      history = pre ++ op :: post ∧
      let atCall := replay i s pre
      ((op = .bind child parent ∧ atCall.val.parents child = none) ∨
        ∃ h, op = .rebind h parent ∧ atCall.val.handles h = some child) ∧
      ∃ path, Walk atCall.val.parents (some parent) path ∧ child ∉ path := by
  induction history generalizing i s with
  | nil => exact .inl now
  | cons c cs ih =>
    obtain edge | ⟨pre,op,post,split,detail⟩ := ih (step i s c) (i+1) now
    · by_cases old : s.val.parents child = some parent
      · exact .inl old
      · exact .inr ⟨[],c,cs,rfl,parent_change_authority s i c child parent old edge⟩
    · exact .inr ⟨c::pre,op,post,by simp [split],detail⟩

theorem source_edge_authority (history : List Change) (child parent : Nat)
    (edge : (replay 0 initial history).val.parents child = some parent) :
    ∃ pre op post, history = pre ++ op :: post ∧
      ((op = .bind child parent ∧ (replay 0 initial pre).val.parents child = none) ∨
        ∃ h original, op = .rebind h parent ∧ pre[h]? = some (.bind child original)) ∧
      ∃ path, Walk (replay 0 initial pre).val.parents (some parent) path ∧ child ∉ path := by
  obtain absent | ⟨pre,op,post,parts,request,walked⟩ := replay_edge_origin _ _ _ _ _ edge
  · contradiction
  · refine ⟨pre,op,post,parts,?_,walked⟩
    obtain first | ⟨h,move,handle⟩ := request
    · exact .inl first
    · obtain ⟨p,original⟩ := source_handle_origin _ _ _ handle
      exact .inr ⟨h,p,move,original⟩

/-- Successful composeFrom followed by join. A registered child binding and
    an existing scope edge are distinct checks in the registry and scope map.
    The budget is for evaluating the already proved terminating ancestor walk. -/
def composeChild (s : State) (fuel index parent child : Nat) (present : Nat → Bool)
    (bound hasKey : Bool) : Option State := do
  let g ← DelegationPreset.joinParent (s.parents parent) present bound hasKey
  guard (s.parents child).isNone
  let joined := change fuel index s (.bind child g)
  guard (joined.parents child == some g)
  return joined

private theorem bind_elsewhere (s : State) (fuel index child g k : Nat) (other : k ≠ child) :
    (change fuel index s (.bind child g)).parents k = s.parents k := by
  simp only [change,requested]
  by_cases existing : Pure.slExisting (s.parents child).isSome = true
  · simp [existing]
  · simp [existing]
    split <;> try rfl
    split <;> simp [replace,other]

/-- Both Agent objects point to the parent's retained generation on return.
    The child does not acquire the parent's agent-local scope as an ancestor. -/
theorem composed_generation (s : State) (fuel index parent child : Nat) (present : Nat → Bool)
    (bound hasKey : Bool) (joined : State) (ok : composeChild s fuel index parent child present bound hasKey = some joined) :
    ∃ g, s.parents parent = some g ∧ present g = true ∧ bound = false ∧ hasKey = true ∧
      s.parents child = none ∧ joined.parents parent = some g ∧ joined.parents child = some g ∧
      joined = change fuel index s (.bind child g) := by
  unfold composeChild at ok
  cases h : DelegationPreset.joinParent (s.parents parent) present bound hasKey with
  | none => simp [h] at ok
  | some g =>
    obtain ⟨parentEdge,retained,fresh,keyed⟩ := (DelegationPreset.joined_exact ..).mp h
    cases old : s.parents child with
    | some link => simp [h,old,guard] at ok
    | none =>
      cases edge : (change fuel index s (.bind child g)).parents child with
      | none => simp [h,old,edge,guard] at ok
      | some link =>
        by_cases same : link = g
        · subst link
          simp [h,old,edge,guard] at ok
          subst joined
          have distinct : parent ≠ child := by rintro rfl; simp [old] at parentEdge
          exact ⟨g,parentEdge,retained,fresh,keyed,rfl,(bind_elsewhere _ _ _ _ _ _ distinct).trans parentEdge,edge,rfl⟩
        · simp [h,old,edge,guard,same] at ok

/-- Evaluate the actual nearest-first scope walk before selecting a provider.
    An unloaded nearest registration masks the rest of the path. -/
def providerAt (r : ExecutorEntry.Registry) (s : State) (fuel key : Nat) :=
  (walk s.parents fuel (some key)).bind (ExecutorEntry.selected r)

private theorem provider_on_path (r : ExecutorEntry.Registry) (s : State) (fuel key : Nat)
    (path : List Nat) (traced : Walk s.parents (s.parents key) path) (enough : path.length < fuel) :
    providerAt r s fuel key =
      match r (some key) with
      | some localRecord => localRecord.installed
      | none => ExecutorEntry.selected r path := by
  have w : Walk s.parents (some key) (key::path) := .next traced
  have found := (bounded s.parents fuel (some key) (key::path)).mpr ⟨w,by simp; omega⟩
  cases h : r (some key) <;> simp [providerAt,found,ExecutorEntry.selected,ExecutorEntry.nearest,h]

/-- The two lookups share their entire tail, including the deployment default.
    Agent-local records, including disposed records, take precedence separately. -/
theorem joined_executor_sources (s : Valid) (fuel index parent child : Nat) (present : Nat → Bool)
    (bound hasKey : Bool) (joined : State) (ok : composeChild s.val fuel index parent child present bound hasKey = some joined)
    (r : ExecutorEntry.Registry) :
    ∃ g path, present g = true ∧ Walk joined.parents (some g) path ∧
      ∀ budget, path.length < budget →
        ∀ key ∈ [parent,child], providerAt r joined budget key =
          match r (some key) with
          | some localRecord => localRecord.installed
          | none => ExecutorEntry.selected r path := by
  obtain ⟨g,_,retained,_,_,_,pEdge,cEdge,same⟩ := composed_generation _ _ _ _ _ _ _ _ _ ok
  have total : Total joined.parents := same.symm ▸ change_terminates fuel index s.val (.bind child g) s.property
  obtain ⟨path,traced⟩ := total (some g)
  refine ⟨g,path,retained,traced,?_⟩
  intro budget enough key mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact provider_on_path _ _ _ _ path (pEdge ▸ traced) enough
  · exact provider_on_path _ _ _ _ path (cEdge ▸ traced) enough

private theorem other_edge (s : State) (fuel index parent target key : Nat) (op : Change)
    (req : requested s op = some (parent,target)) (other : key ≠ parent) :
    (change fuel index s op).parents key = s.parents key := by
  simp only [change,req]
  split <;> try rfl
  split <;> simp [replace,other]

private theorem preserve_walk {p : Parents} {start : Option Nat} {path : List Nat} (w : Walk p start path)
    (next : Parents) (kept : ∀ k ∈ path, next k = p k) : Walk next start path := by
  induction w with
  | root => exact .root
  | @next k tail rest ih =>
    apply Walk.next
    rw [kept k (by simp)]
    exact ih (fun n hn => kept n (List.mem_cons_of_mem _ hn))

/-- Moving the parent Agent to another preset, even one with the same display
    name, cannot redirect the already composed child. Executor records are held
    fixed across this individual binding change; independent unloads are separate. -/
theorem moving_parent_preserves_child_executor (s : State) (fuel index parent child : Nat)
    (present : Nat → Bool) (bound hasKey : Bool) (joined : State)
    (ok : composeChild s fuel index parent child present bound hasKey = some joined)
    (path : List Nat) (w : Walk joined.parents (some child) path)
    (move : Change) (target n budget : Nat) (req : requested joined move = some (parent,target))
    (enough : path.length ≤ budget) (r : ExecutorEntry.Registry) :
    providerAt r (change budget n joined move) budget child = providerAt r joined budget child := by
  obtain ⟨g,old,_,_,_,fresh,parentEdge,childEdge,_⟩ := composed_generation _ _ _ _ _ _ _ _ _ ok
  have distinct : parent ≠ child := by rintro rfl; simp [fresh] at old
  cases w with
  | @next _ tail rest =>
    have suffixWalk : Walk joined.parents (some g) tail := childEdge ▸ rest
    have parentWalk : Walk joined.parents (some parent) (parent::tail) := .next (parentEdge ▸ suffixWalk)
    have absent := (List.nodup_cons.mp (chain_no_repeated_scope parentWalk)).1
    have original := Walk.next rest
    have moved := preserve_walk original (change budget n joined move).parents (by
      intro k inside
      apply other_edge _ _ _ _ _ _ _ req
      rintro rfl
      exact (List.mem_cons.mp inside).elim distinct absent)
    simp [providerAt,(bounded ..).mpr ⟨moved,enough⟩,(bounded ..).mpr ⟨original,enough⟩]

/-- Every valid source join is represented for all sufficiently large walk
    budgets. The fresh child is checked against the complete generation chain. -/
theorem valid_join_is_represented (s : State) (index parent child g fuel : Nat) (present : Nat → Bool)
    (path : List Nat) (edge : s.parents parent = some g) (retained : present g = true)
    (fresh : s.parents child = none) (ancestry : Walk s.parents (some g) path)
    (acyclic : child ∉ path) (enough : path.length ≤ fuel) :
    (composeChild s fuel index parent child present false true).isSome = true := by
  have walked := (bounded ..).mpr ⟨ancestry,enough⟩
  have selected := (DelegationPreset.joined_exact (s.parents parent) present false true g).mpr ⟨edge,retained,rfl,rfl⟩
  have noCycle : ¬ ∃ k ∈ path, Pure.slCycle (k == child) = true := by
    rintro ⟨k,inside,test⟩
    have eq : k = child := by simpa [Pure.slCycle] using test
    exact acyclic (eq ▸ inside)
  simp [composeChild,selected,fresh,change,requested,Pure.slExisting,walked,noCycle,replace,guard]

def childBody (r : ExecutorEntry.Registry) (s : State) (fuel child : Nat) (calls : List ExecutorEntry.Call)
    (i : Nat) (gate : String) (q : Approval.Question) (st : Approval.Stages) :=
  (walk s.parents fuel (some child)).bind fun path => ExecutorEntry.rootBody r path calls i gate q st

/-- A default delegation with no Agent-local executor records at dispatch uses
    the same provider as the parent, while the scheduled slot still needs its
    own effective gate. Parameterize external observations as in rootBody. -/
theorem inherited_body_uses_parent_provider (s : Valid) (fuel index parent child budget : Nat)
    (present : Nat → Bool) (bound hasKey : Bool) (joined : State)
    (ok : composeChild s.val fuel index parent child present bound hasKey = some joined)
    (group tool : String) (input : DelegationPreset.Input) (checks : DelegationPreset.Checks)
    (picked : DelegationPreset.stock group tool input checks = some .inherit)
    (r : ExecutorEntry.Registry) (parentLocal : r (some parent) = none) (childLocal : r (some child) = none)
    (calls : List ExecutorEntry.Call) (i : Nat) (p : ExecutorEntry.Instance) (gate : String)
    (q : Approval.Question) (st : Approval.Stages) (entered : childBody r joined budget child calls i gate q st = some p) :
    input = .omitted ∧ providerAt r joined budget parent = some p ∧ (calls.map ExecutorEntry.Call.id).Nodup ∧
      (∃ c, calls[i]? = some c ∧ (p.kind ≠ .ptc ∨ c.name = "run_code")) ∧
      (gate = "allow" ∨ gate = "ask" ∧ Approval.accepted q) ∧ Approval.runnable st := by
  obtain ⟨path,walked,body⟩ := Option.bind_eq_some_iff.mp entered
  obtain ⟨ids,chosen,name,auth,ready⟩ := (ExecutorEntry.public_body_iff ..).mp body
  obtain ⟨g,_,_,_,_,_,parentEdge,childEdge,_⟩ := composed_generation _ _ _ _ _ _ _ _ _ ok
  have ⟨trace,len⟩ := (bounded ..).mp walked
  cases trace with
  | @next _ tail rest =>
    have parentWalk : Walk joined.parents (some parent) (parent::tail) := .next (by rwa [parentEdge,←childEdge])
    have seen := (bounded joined.parents budget (some parent) (parent::tail)).mpr ⟨parentWalk,len⟩
    have same : providerAt r joined budget parent = some p := by
      simpa [providerAt,seen,ExecutorEntry.selected,ExecutorEntry.nearest,parentLocal,childLocal] using chosen
    exact ⟨(DelegationPreset.stock_only_inherits _ _ _ _ _ picked).1,same,ids,name,auth,ready⟩

end HarnessSecurity.ScopeLineage
