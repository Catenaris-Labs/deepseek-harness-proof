import BytePreview

namespace HarnessSecurity.ByteOptions
open Lean

inductive Primitive where
  | text
  | number

inductive Shape where
  | primitive (p : Primitive)
  | object (members : List (String × Primitive))

def primitive : Primitive → Json → Option Json
  | .text, .str s => some (.str s)
  | .number, .num n => some (.num n)
  | _, _ => none

def field (j : Json) (key : String) := (j.getObjVal? key).toOption

/-- The emitted input schema uses optional named fields and Zod's default
    object projection. A present ill-typed field fails the entire object. -/
def objectOf (members : List (String × α)) (decode : α → Json → Option Json) (j : Json) : Option Json := do
  let _ ← j.getObj?.toOption
  let rows ← members.mapM fun (key,p) => do
    match field j key with
    | none => return none
    | some v => return some (key,← decode p v)
  return Json.mkObj rows.reduceOption

def project : Shape → Json → Option Json
  | .primitive p => primitive p
  | .object members => objectOf members primitive

/-- Numeric values here have already been rounded by the host JSON parser.
    The decimal representation denotes the observed JS number. -/
def numberField (value : Option Json) : BytePreview.Field :=
  match value with
  | none => .absent
  | some (.num n) =>
    let divisor : Int := 10 ^ n.exponent
    if n.mantissa % divisor = 0 then .integer (n.mantissa / divisor) else .unsafeNumber
  | _ => .unsafeNumber

def range (j : Json) : Option (Option (Option Nat × Option Nat)) := do
  match field j "range" with
  | none => return none
  | some v =>
    let offset ← BytePreview.checked 0 (numberField (field v "offset"))
    let length ← BytePreview.checked 1 (numberField (field v "length"))
    return some (offset,length)

def baseFile (j : Json) := (field j "baseFile").bind fun v => v.getStr?.toOption

end HarnessSecurity.ByteOptions
