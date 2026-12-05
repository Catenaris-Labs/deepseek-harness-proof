import PiJSONNumber
import Lean.Data.Json

namespace HarnessSecurity.CordisJson
open Lean

/-- Numbers represent the value read by the JS transport. A decimal outside
    the finite binary64 range is rejected by the strict Zod number codec. -/
def finite (n : JsonNumber) : Bool :=
  PiJSONNumber.nearestBits n.mantissa.natAbs (10 ^ n.exponent) < PiJSONNumber.infinityBits

/-- Every object constructed by this record codec omits the reserved key,
    including objects reached through lists or other records. -/
inductive Safe : Json → Prop where
  | null : Safe .null
  | bool (b : Bool) : Safe (.bool b)
  | str (s : String) : Safe (.str s)
  | num (n : JsonNumber) (h : finite n = true) : Safe (.num n)
  | arr (xs : List Json) (children : ∀ j ∈ xs, Safe j) : Safe (.arr xs.toArray)
  | obj (fs : List (String × Json))
      (keys : ∀ f ∈ fs, f.1 ≠ "__proto__") (children : ∀ f ∈ fs, Safe f.2) : Safe (Json.mkObj fs)

private abbrev Checked := {j : Json // Safe j}
private abbrev Field := {f : String × Json // f.1 ≠ "__proto__" ∧ Safe f.2}
private abbrev Tree := Std.DTreeMap.Internal.Impl String (fun _ => Json)

private def array (xs : List Checked) : Checked :=
  ⟨.arr (xs.map Subtype.val).toArray, .arr _ (by simpa using fun (x : Checked) (_ : x ∈ xs) => x.property)⟩

private def object (fs : List Field) : Checked :=
  ⟨Json.mkObj (fs.map Subtype.val), .obj _ (by simpa using fun (f : Field) (_ : f ∈ fs) => f.property.1)
    (by simpa using fun (f : Field) (_ : f ∈ fs) => f.property.2)⟩

/-- Store the numeric observation in the same decimal representation as the
    existing binary64 wire model. This covers rounding before schema parsing. -/
def normalized (n : JsonNumber) : Option JsonNumber := do
  let .num out ← (Json.parse (PiJSONNumber.number n)).toOption | none
  return out

private def readNumber (n : JsonNumber) : Option Checked :=
  if finite n then do
    let out ← normalized n
    if h : finite out then return ⟨.num out,.num out h⟩ else none
  else none

mutual
  private def readValue : Json → Option Checked
    | .null => some ⟨.null,.null⟩
    | .str s => some ⟨.str s,.str s⟩
    | .bool b => some ⟨.bool b,.bool b⟩
    | .num n => readNumber n
    | .arr ⟨xs⟩ => (readItems xs).map array
    | .obj ⟨⟨fs⟩⟩ => (readFields fs).map object
  termination_by v => sizeOf v
  private def readItems : List Json → Option (List Checked)
    | [] => some []
    | x :: xs => return (← readValue x) :: (← readItems xs)
  termination_by xs => sizeOf xs
  private def readFields : Tree → Option (List Field)
    | .leaf => some []
    | .inner _ key value left right => do
      let before ← readFields left
      let after_ ← readFields right
      if h : key = "__proto__" then return before ++ after_
      else
        let child ← readValue value
        return before ++ ⟨(key,child.val),h,child.property⟩ :: after_
  termination_by t => sizeOf t
end

def decode (input : Json) : Option Json := (readValue input).map Subtype.val

theorem scalar_values (text : String) (flag : Bool) :
    decode .null = some .null ∧ decode (.str text) = some (.str text) ∧
    decode (.bool flag) = some (.bool flag) := by
  simp [decode,readValue]

private theorem items_eq (xs : List Json) :
    (readItems xs).map (List.map Subtype.val) = xs.mapM decode := by
  induction xs with
  | nil => simp [readItems]
  | cons x xs ih =>
    cases head : readValue x <;> cases tail : readItems xs <;>
      simp [readItems,decode,List.mapM_cons,← ih,head,tail]

theorem array_eq (xs : Array Json) :
    decode (.arr xs) = (xs.toList.mapM decode).map (fun ys => Json.arr ys.toArray) := by
  cases xs with
  | mk xs =>
    rw [← items_eq]
    cases h : readItems xs <;> simp [decode,readValue,h,array]

private def fieldValues (fields : List (String × Json)) :=
  (fields.filter (fun p => p.1 != "__proto__")).mapM fun f => (decode f.2).map (f.1,·)

private abbrev entries (t : Tree) := Std.DTreeMap.Internal.Impl.Const.toList t

private theorem field_append (xs ys : List (String × Json)) :
    fieldValues (xs ++ ys) = (do return (← fieldValues xs) ++ (← fieldValues ys)) := by
  simp [fieldValues,List.mapM_append]

private theorem field_cons (key : String) (v : Json) (xs : List (String × Json)) :
    fieldValues ((key,v)::xs) = if key = "__proto__" then fieldValues xs
    else (do return (key,← decode v) :: (← fieldValues xs)) := by
  by_cases h : key = "__proto__" <;> simp [fieldValues,h,List.mapM_cons]
  cases decode v <;> rfl

private theorem fold_entries (t : Tree) (acc : List (String × Json)) :
    t.foldr (fun k v xs => (k,v) :: xs) acc = entries t ++ acc := by
  induction t generalizing acc with
  | leaf => rfl
  | inner n key val left right l r =>
    let push := fun (k : String) (v : Json) (xs : List (String × Json)) => (k,v) :: xs
    change left.foldr push ((key,val) :: right.foldr push acc) =
      left.foldr push ((key,val) :: entries right) ++ acc
    rw [l,l,r]
    simp

private theorem fields_eq (t : Tree) :
    (readFields t).map (List.map Subtype.val) = fieldValues (entries t) := by
  induction t with
  | leaf => change (readFields .leaf).map _ = fieldValues []; simp [readFields,fieldValues]
  | inner n key val left right l r =>
    have order : (entries (Std.DTreeMap.Internal.Impl.inner n key val left right)) =
        entries left ++ (key,val) :: entries right := by
      change left.foldr _ _ = _
      rw [fold_entries]
      rfl
    rw [order,field_append,field_cons,← l,← r]
    by_cases skip : key = "__proto__" <;> cases hl : readFields left <;>
      cases hr : readFields right <;> cases hv : readValue val <;>
      simp [readFields,skip,hl,hr,hv,decode]

theorem object_eq (fs : Std.TreeMap.Raw String Json compare) :
    decode (.obj fs) =
      (((fs.toList.filter (fun p => p.1 != "__proto__")).mapM fun f =>
        (decode f.2).map (f.1,·))).map Json.mkObj := by
  obtain ⟨⟨tree⟩⟩ := fs
  change decode (.obj ⟨⟨tree⟩⟩) = (fieldValues (entries tree)).map _
  rw [← fields_eq]
  cases h : readFields tree <;> simp [decode,readValue,h,object]

theorem output_safe (input output : Json) (accepted : decode input = some output) : Safe output := by
  obtain ⟨value,_,rfl⟩ := Option.map_eq_some_iff.mp accepted
  exact value.property

theorem number_accepted (n m : JsonNumber) : decode (.num n) = some (.num m) ↔
    finite n = true ∧ normalized n = some m ∧ finite m = true := by
  by_cases h : finite n
  · cases hm : normalized n with
    | none => simp [decode,readValue,readNumber,h,hm]
    | some out =>
      by_cases ho : finite out <;> simp [decode,readValue,readNumber,h,hm,ho]
      all_goals grind
  · simp [decode,readValue,readNumber,h]

end HarnessSecurity.CordisJson
