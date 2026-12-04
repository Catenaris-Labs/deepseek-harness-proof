import PiBodyValue
import PiObjectKeys
import «PiTranscriptProgram.types»

namespace HarnessSecurity.PiStrictSchema
open PiBody

abbrev Fields := List (String × Value)

private def missing (v : Value) := v.scalarEq .undef

private def arrayContains (v needle : Value) :=
  match v with
  | .arr vs => vs.any (fun x => x.scalarEq needle)
  | _ => false

def structured (schema : Value) :=
  let ty := schema.get "type"
  ty.scalarEq (.str "object") || ty.scalarEq (.str "array") ||
    arrayContains ty (.str "object") || arrayContains ty (.str "array") ||
    !missing (schema.get "properties") || !missing (schema.get "items")

mutual
  def allowsNull : Value → Bool
    | .obj fs =>
      let s := Value.obj fs
      (s.get "type").scalarEq (.str "null") || arrayContains (s.get "type") (.str "null") ||
        (s.get "const").scalarEq .null || arrayContains (s.get "enum") .null || nullUnion fs
    | _ => false
  termination_by s => sizeOf s

  private def nullUnion : Fields → Bool
    | [] => false
    | ("anyOf",.arr xs)::_ => anyNull xs
    | ("anyOf",_)::_ => false
    | _::rest => nullUnion rest
  termination_by fs => sizeOf fs

  private def anyNull : List Value → Bool
    | [] => false
    | x::xs => allowsNull x || anyNull xs
  termination_by xs => sizeOf xs
end

private def keysInOrder (a b : String) : Bool :=
  match PiObjectKeys.index a, PiObjectKeys.index b with
  | some i,some j => i ≤ j
  | none,some _ => false
  | _,_ => true

def propertyNames (schema : Value) : List String :=
  match schema.get "properties" with
  | .obj props => (props.map Prod.fst).mergeSort keysInOrder
  | _ => []

private def requiredNames (v : Value) : Option (List String) :=
  match v with
  | .undef => some []
  | .arr xs => xs.mapM fun x => match x with | .str k => some k | _ => none
  | _ => none

def permittedKeywords (s : Value) := Pure.piUnsupportedSchemaKeys.toList.all fun k => missing (s.get k)

private def validate (s : Value) : Option (List String) := do
  guard (permittedKeywords s)
  guard (!Pure.piSchemaUntyped (missing (s.get "type")) (missing (s.get "anyOf")) (missing (s.get "enum")))
  if !(s.get "type").scalarEq (.str "object") then
    guard (missing (s.get "properties"))
    return []
  let extra := s.get "additionalProperties"
  guard (!Pure.piSchemaBadExtras (missing extra) (extra.scalarEq (.bool false)))
  match s.get "properties" with
  | .undef | .obj _ => pure ()
  | _ => none
  let required ← requiredNames (s.get "required")
  guard (required.all (propertyNames s).contains)
  return required

def optionalProperty (required : Bool) (v : Value) : Value :=
  if Pure.piWrapOptional required (allowsNull v) then
    .obj [("anyOf",.arr [v,.obj [("type",.str "null")]])]
  else v

def closeObject (names : List String) (fields : Fields) : Value :=
  .obj (Value.setField "additionalProperties" (.bool false)
    (Value.setField "required" (.arr (names.map Value.str)) fields))

private def finish (s : Value) (fields : Fields) :=
  if (s.get "type").scalarEq (.str "object") then closeObject (propertyNames s) fields else .obj fields

/- Traverse only schema-valued members. Arbitrary annotation values pass through.
    A failed child rejects the entire clone. Mutation of a shared graph and
    custom provider rejection hooks are outside the Responses JSON-tree domain. -/
mutual
  def node : Value → Option Value
    | .obj fields => do
      let required ← validate (.obj fields)
      let fs ← visitFields required fields
      return finish (.obj fields) fs
    | _ => none
  termination_by v => sizeOf v

  private def visitFields (required : List String) : Fields → Option Fields
    | [] => some []
    | (k,v)::rest => do
      let next : Value ← match k,v with
        | "anyOf",.undef | "properties",.undef | "items",.undef => some v
        | "anyOf",.arr (x::xs) => do
          guard (!structured x)
          let first ← node x
          pure (.arr (first :: (← variants xs)))
        | "anyOf",_ | "items",.arr _ => none
        | "properties",.obj props => do pure (.obj (← properties required props))
        | "items",child => node child
        | _,_ => some v
      return (k,next) :: (← visitFields required rest)
  termination_by fs => sizeOf fs

  private def variants : List Value → Option (List Value)
    | [] => some []
    | x::xs => do
      guard (!structured x)
      let v ← node x
      return v :: (← variants xs)
  termination_by xs => sizeOf xs

  private def properties (required : List String) : Fields → Option Fields
    | [] => some []
    | (k,v)::rest => do
      let converted ← node v
      return (k,optionalProperty (required.contains k) converted) :: (← properties required rest)
  termination_by fs => sizeOf fs
end

def compile (s : Value) : Option Value :=
  if (s.get "type").scalarEq (.str "object") then node s else none

private theorem get_set (fs : Fields) (key : String) (x : Value) :
    (Value.obj (Value.setField key x fs)).get key = x := by
  induction fs with
  | nil => simp [Value.setField,Value.get]
  | cons p rest ih =>
    by_cases h : p.1 = key
    · simp [Value.setField,h,Value.get]
    · simpa [Value.setField,h,Value.get,List.find?] using ih

theorem sealed_fields (fs : Fields) (names : List String) :
    (closeObject names fs).get "additionalProperties" = .bool false ∧
      (closeObject names fs).get "required" = .arr (names.map Value.str) := by
  refine ⟨get_set ..,?_⟩
  unfold closeObject
  rw [show (Value.obj (Value.setField "additionalProperties" (.bool false)
    (Value.setField "required" (.arr (names.map Value.str)) fs))) =
    (Value.obj (Value.setField "required" (.arr (names.map Value.str)) fs)).put
      "additionalProperties" (.bool false) from rfl]
  rw [Value.get_put_other _ _ _ _ (by decide) ⟨_,rfl⟩, get_set]

theorem compiled_object (s out : Value) (ok : compile s = some out) :
    (s.get "type").scalarEq (.str "object") = true ∧
    out.get "additionalProperties" = .bool false ∧
    out.get "required" = .arr ((propertyNames s).map Value.str) := by
  unfold compile at ok
  split at ok
  next h =>
    refine ⟨h,?_⟩
    cases s <;> try contradiction
    rename_i fields
    rw [node] at ok
    cases a : validate (.obj fields) with
    | none => simp [a] at ok
    | some req =>
      cases b : visitFields req fields with
      | none => simp [a,b] at ok
      | some fs =>
        simp [a,b,finish,h] at ok
        subst out
        exact sealed_fields ..
  next => contradiction

theorem blocked_keyword_rejects (fs : Fields) (key : String)
    (listed : key ∈ Pure.piUnsupportedSchemaKeys.toList)
    (present : missing ((Value.obj fs).get key) = false) :
    node (.obj fs) = none := by
  have rejected : permittedKeywords (.obj fs) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have allKeys := List.all_eq_true.mp h
    have contrad := allKeys key listed
    simp [present] at contrad
  rw [node]
  simp [validate,rejected]

theorem optional_rule (required : Bool) (v : Value) :
    (required || allowsNull v) = false →
    optionalProperty required v = .obj [("anyOf",.arr [v,.obj [("type",.str "null")]])] := by
  intro h
  cases required <;> cases nullable : allowsNull v <;> simp_all [optionalProperty,Pure.piWrapOptional]

end HarnessSecurity.PiStrictSchema
