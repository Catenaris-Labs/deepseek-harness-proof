import StockEvents
import RecordEqualityProgram

namespace HarnessSecurity.RecordEquality
open RecordEqualityProgram

/-- A JS string as UTF-16 code units, including unpaired surrogates. -/
abbrev Text := List UInt16

/-- Number tokens are finite binary64 bit patterns, canonicalizing signed zero
    on entry. Functions reached through a prototype have opaque identities. -/
inductive Value where
  | undef | null | boolean (b : Bool) | number (token : UInt64) | string (s : Text)
  | object (id : Nat) | function (id : Nat)
  deriving DecidableEq

def finiteNumber (bits : UInt64) : Value :=
  .number (if bits == 0x8000000000000000 then 0 else bits)

def Value.objectId : Value → Option Nat | .object n => some n | _ => none
def Value.isObject (v : Value) := v.objectId.isSome || decide (v = .null)

/-- The parsed left operand is finite and acyclic. Object identity is retained
    across aliases; own enumerable keys stay in Object.keys order. -/
inductive Tree where
  | scalar (value : Value) (noObject : value.objectId = none)
  | node (id : Nat) (array : Bool) (keys : List Text) (child : {k // k ∈ keys} → Tree)

def Tree.root : Tree → Value | .scalar v _ => v | .node id .. => .object id

/-- Observations on the right operand. Lookup includes inherited properties;
    none means the property is absent, some .undef is present but undefined. -/
structure Heap where
  array : Nat → Bool
  keyCount : Nat → Nat
  lookup : Nat → Text → Option Value

def compareTree (heap : Heap) (left : Tree) (right : Value) : Bool :=
  match left with
  | .scalar v _ =>
    compareStep (decide (v = right)) v.isObject right.isObject
      (decide (v = .null)) (decide (right = .null)) false false ([] : List Unit) 0
      (fun _ => (none : Option Value)) (fun _ _ => false)
  | .node id arr keys child =>
    let ref := right.objectId
    compareStep (decide (Value.object id = right)) true right.isObject false (decide (right = .null))
      arr (ref.any heap.array) keys.attach ((ref.map heap.keyCount).getD 0)
      (fun k => ref.bind fun r => heap.lookup r k.val)
      (fun k v => compareTree heap (child k) v)
termination_by structural left

def compareRecord (heap : Heap) (prev next : Option Tree) : Bool :=
  compareTree heap (prev.getD (.scalar .undef rfl)) ((next.map Tree.root).getD .undef)

/-- A declarative relation on the two operands. A shared identity suffices.
    Distinct containers must agree on kind and own-key count, and every left
    own key must resolve on the right to a recursively matching value. -/
inductive Matches (h : Heap) : Tree → Value → Prop where
  | identical (t : Tree) : Matches h t t.root
  | fields (l r : Nat) (arr : Bool) (ks : List Text) (child : {k // k ∈ ks} → Tree)
      (kind : arr = h.array r) (count : ks.length = h.keyCount r)
      (values : {k // k ∈ ks} → Value) (found : ∀ k, h.lookup r k.val = some (values k))
      (nested : ∀ k, Matches h (child k) (values k)) :
      Matches h (.node l arr ks child) (.object r)

private theorem scalar_result (h : Heap) (a b : Value) (ha : a.objectId = none) :
    compareTree h (.scalar a ha) b = true ↔ a = b := by
  cases a <;> cases b <;> simp_all [compareTree,compareStep,Value.isObject,Value.objectId]
  simp [Value.objectId] at ha

private theorem objects_result (h : Heap) (l r : Nat) (arr : Bool) (ks : List Text)
    (child : {k // k ∈ ks} → Tree) :
    compareTree h (.node l arr ks child) (.object r) = true ↔ l = r ∨
      arr = h.array r ∧ ks.length = h.keyCount r ∧
        ∀ k, ∃ v, h.lookup r k.val = some v ∧ compareTree h (child k) v = true := by
  by_cases ids : l = r <;> simp [compareTree,compareStep,Value.objectId,Value.isObject,ids,List.all_eq_true,Option.any_eq_true]

private theorem object_only (h : Heap) (l : Nat) (arr : Bool) (ks : List Text)
    (child : {k // k ∈ ks} → Tree) (v : Value) (hv : v.objectId = none) :
    compareTree h (.node l arr ks child) v = false := by
  cases v <;> simp_all [compareTree,compareStep,Value.objectId,Value.isObject]

/-- Exact acceptance condition of the translated comparator on finite source
    trees; lookup and identity are observations from the same heap. -/
theorem compare_correct (h : Heap) (left : Tree) (right : Value) :
    compareTree h left right = true ↔ Matches h left right := by
  induction left generalizing right with
  | scalar a ha =>
    rw [scalar_result]
    constructor
    · rintro rfl
      exact .identical _
    · intro rel
      cases rel
      rfl
  | node l arr ks child ih =>
    constructor
    · intro accepted
      cases hv : right.objectId with
      | none => simp [object_only h l arr ks child right hv] at accepted
      | some r =>
        have eq : right = .object r := by cases right <;> simp_all [Value.objectId]
        subst right
        rcases (objects_result ..).1 accepted with id | ⟨kind,count,all⟩
        · subst r
          exact .identical _
        · choose vals found ok using all
          exact .fields _ _ _ _ _ kind count vals found (fun k => (ih k _).1 (ok k))
    · intro rel
      cases rel with
      | identical => exact (objects_result ..).2 (Or.inl rfl)
      | fields _ _ _ _ _ kind count vals found nested =>
        apply (objects_result ..).2
        refine Or.inr ⟨kind,count,?_⟩
        intro k
        exact ⟨vals k,found k,(ih k _).2 (nested k)⟩

def Value.rename (f : Text → Text) : Value → Value
  | .string s => .string (f s)
  | other => other

private theorem rename_eq (f : Text → Text) (inj : Function.Injective f) (a b : Value) :
    a.rename f = b.rename f ↔ a = b := by
  cases a <;> cases b <;> simp [Value.rename,inj.eq_iff]

@[simp] private theorem rename_id (f : Text → Text) (v : Value) :
    (v.rename f).objectId = v.objectId := by cases v <;> rfl

@[simp] private theorem rename_null (f : Text → Text) (v : Value) :
    v.rename f = .null ↔ v = .null := by cases v <;> simp [Value.rename]

@[simp] private theorem rename_ref (f : Text → Text) (id : Nat) (v : Value) :
    Value.object id = v.rename f ↔ Value.object id = v := by cases v <;> simp [Value.rename]

def Tree.rename (f : Text → Text) : Tree → Tree
  | .scalar v h => .scalar (v.rename f) (by simpa using h)
  | .node id arr keys child => .node id arr keys (fun k => (child k).rename f)

@[simp] private theorem rename_root (f : Text → Text) (t : Tree) :
    (t.rename f).root = t.root.rename f := by cases t <;> rfl

def Heap.rename (heap : Heap) (f : Text → Text) : Heap :=
  { heap with lookup := fun id k => (heap.lookup id k).map (Value.rename f) }

/-- The comparison of finite records is unchanged by an injective recoding of
    their string values, even at arbitrary depth. Keys and identities stay fixed. -/
theorem compare_rename (heap : Heap) (f : Text → Text) (inj : Function.Injective f)
    (t : Tree) (v : Value) :
    compareTree (heap.rename f) (t.rename f) (v.rename f) = compareTree heap t v := by
  induction t generalizing v with
  | scalar a h => simp [Tree.rename,compareTree,Value.isObject,rename_eq f inj]
  | node id arr keys child ih =>
    simp only [Tree.rename,compareTree,rename_ref,Value.isObject,rename_null,rename_id,Heap.rename]
    unfold compareStep
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    apply congrArg (List.all keys.attach)
    funext k
    cases hv : v.objectId with
    | none => rfl
    | some ref =>
      cases hr : heap.lookup ref k.val with
      | none => simp [hr]
      | some val => simpa [hr, Heap.rename] using ih k val

theorem record_rename (heap : Heap) (f : Text → Text) (inj : Function.Injective f)
    (p q : Option Tree) :
    compareRecord (heap.rename f) (p.map (Tree.rename f)) (q.map (Tree.rename f)) =
      compareRecord heap p q := by
  rw [compareRecord,compareRecord,← compare_rename heap f inj]
  congr 1
  · cases p <;> rfl
  · cases q <;> simp [Value.rename]

open StockEvents

/-- Exact condition for emitting a record notice, including insertions and
    deletions (Map.get represents a missing record as undefined). -/
theorem record_notice_iff (h : Heap) (p q : Snapshot String) (r s : Snapshot Tree) (k : String) :
    (.record,k) ∈ notices (compareRecord h) p q r s ↔
      (k ∈ r.keys ∨ k ∈ s.keys) ∧
      ¬ Matches h ((r.get k).getD (.scalar .undef rfl)) (((s.get k).map Tree.root).getD .undef) := by
  simp [notices,changed_iff,compareRecord,← compare_correct]

theorem observed_record_iff (h : Heap) (p q : Snapshot String) (r s : Snapshot Tree) (k : String)
    (visits : Nat → Visit) (owner : ∀ i, (visits i).client.answers = true)
    (openQ : ∀ i, (visits i).closed = false) :
    (.record,k) ∈ (delivered visits (notices (compareRecord h) p q r s)).filterMap unpack ↔
      (k ∈ r.keys ∨ k ∈ s.keys) ∧
      ¬ Matches h ((r.get k).getD (.scalar .undef rfl)) (((s.get k).map Tree.root).getD .undef) := by
  rw [delivered,recover_updates visits 0 _ owner openQ,record_notice_iff]

/-- Across any two parsed reloads, an open full observer can distinguish runs
    exactly when their ordered lists of changed reference or record names differ. -/
theorem full_observer_iff (h h' : Heap) (p q p' q' : Snapshot String) (r s r' s' : Snapshot Tree)
    (visits : Nat → Visit) (owner : ∀ i, (visits i).client.answers = true)
    (openQ : ∀ i, (visits i).closed = false) :
    delivered visits (notices (compareRecord h) p q r s) =
      delivered visits (notices (compareRecord h') p' q' r' s') ↔
    notices (compareRecord h) p q r s = notices (compareRecord h') p' q' r' s' := by
  constructor
  · intro same
    have decoded := congrArg (List.filterMap unpack) same
    simpa only [delivered,recover_updates visits 0 _ owner openQ] using decoded
  · exact congrArg (delivered visits)

def transform (f : α → β) (s : Snapshot α) : Snapshot β :=
  ⟨s.keys,fun k => (s.get k).map f⟩

/-- Fixed record and reference names and recipient observations. Both runs may
    add, delete or change any entry. Injective substitutions preserve the exact
    public notification sequence without assuming record comparison results. -/
theorem credential_notices_rename (heap : Heap) (atDelivery : Nat → Visit)
    (f : Text → Text) (faithful : Function.Injective f) (g : String → String)
    (distinct : Function.Injective g) (p q : Snapshot String) (r s : Snapshot Tree) :
    delivered atDelivery (notices (compareRecord (heap.rename f))
      (transform g p) (transform g q) (transform (Tree.rename f) r) (transform (Tree.rename f) s)) =
    delivered atDelivery (notices (compareRecord heap) p q r s) := by
  apply credential_noninterference <;> try rfl
  · intro k _
    change ((p.get k).map g == (q.get k).map g) = (p.get k == q.get k)
    cases hp : p.get k <;> cases hq : q.get k <;> simp [distinct.eq_iff]
  · intro k _
    exact record_rename heap f faithful _ _

end HarnessSecurity.RecordEquality
