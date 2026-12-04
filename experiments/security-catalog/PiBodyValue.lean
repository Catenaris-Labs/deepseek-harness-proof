import Lean.Data.Json

namespace HarnessSecurity.PiBody

/-- Plain provider records. An own property set to undefined is preserved
    through object spread and disappears on JSON encoding. -/
inductive Value where
  | undef | null | bool (b : Bool) | str (s : String) | num (n : Lean.JsonNumber)
  | arr (items : List Value) | obj (fields : List (String × Value))
  deriving Inhabited, Repr

namespace Value

def get (v : Value) (k : String) : Value :=
  match v with
  | .obj fields => ((fields.find? (fun p => p.1 == k)).map Prod.snd).getD .undef
  | .arr items => if k = "length" then .num items.length else .undef
  | _ => .undef

def atKey (v key : Value) := match key with
  | .str k => v.get k
  | _ => .undef

def setField (k : String) (x : Value) : List (String × Value) → List (String × Value)
  | [] => [(k,x)]
  | p :: ps => if p.1 = k then (k,x) :: ps else p :: setField k x ps

def put (v : Value) (k : String) (x : Value) : Value :=
  match v with
  | .obj fields => .obj (setField k x fields)
  | _ => .undef

theorem get_put_other (v : Value) (k name : String) (x : Value)
    (other : k ≠ name) (object : ∃ fields, v = .obj fields) :
    (put v k x).get name = v.get name := by
  obtain ⟨fields,rfl⟩ := object
  have distinct : (k == name) = false := by simpa using other
  simp only [put,get]
  suffices h : (setField k x fields).find? (fun p => p.1 == name) =
      fields.find? (fun p => p.1 == name) by rw [h]
  induction fields with
  | nil => simp [setField,List.find?,other]
  | cons p ps ih =>
    by_cases hit : p.1 = k
    · simp [setField,hit,List.find?,distinct]
    · simp [setField,hit,List.find?,ih]

def assign (dest src : Value) := match src with
  | .obj fields => fields.foldl (fun (v : Value) (p : String × Value) => put v p.1 p.2) dest
  | _ => dest

def assignFields (dest : List (String × Value)) (src : Value) :=
  match src with
  | .obj fields => fields.foldl (fun (acc : List (String × Value)) (p : String × Value) => setField p.1 p.2 acc) dest
  | _ => dest

theorem assign_to_object (dest : List (String × Value)) (src : Value) :
    assign (.obj dest) src = .obj (assignFields dest src) := by
  cases src <;> try rfl
  rename_i fields
  induction fields generalizing dest with
  | nil => rfl
  | cons p ps ih => exact ih (setField p.1 p.2 dest)

def truth : Value → Bool
  | .undef | .null => false
  | .bool b => b
  | .str s => !s.isEmpty
  | .num n => n.mantissa != 0
  | .arr _ | .obj _ => true

def coalesce (x y : Value) := match x with
  | .undef | .null => y
  | _ => x

/-- The lifted files only compare scalars with strict equality. -/
def scalarEq : Value → Value → Bool
  | .undef,.undef | .null,.null => true
  | .str a,.str b => a == b
  | .bool a,.bool b => a == b
  | .num a,.num b => compare a b == .eq
  | _,_ => false

def greater : Value → Value → Bool
  | .num a,.num b => decide (b < a)
  | _,_ => false

def maxNum (a b : Value) := if greater a b then a else b

/-- The observation is the parsed JSON body. Object member order and the
    lexical spelling of numbers are outside this observation. -/
partial def json : Value → Lean.Json
  | .undef | .null => .null
  | .str s => .str s
  | .num n => .num n
  | .bool b => .bool b
  | .arr vs => .arr (vs.map json).toArray
  | .obj fs => Lean.Json.mkObj (fs.filterMap fun (k,v) =>
    match v with | .undef => none | _ => some (k,json v))

end Value

end HarnessSecurity.PiBody
