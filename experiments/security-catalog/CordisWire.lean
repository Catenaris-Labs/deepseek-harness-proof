import GatewayApply

namespace HarnessSecurity.CordisWire
open Lean
abbrev Decode := Json → Option Json

def textValue (j : Json) : Option Json := j.getStr?.toOption.map Json.str
def boolValue (j : Json) : Option Json := j.getBool?.toOption.map Json.bool
def literal (v : Json) (j : Json) : Option Json := if j == v then some v else none
def either (ds : List Decode) (j : Json) := ds.findSome? (fun d => d j)
def arrayOf (d : Decode) (j : Json) : Option Json := do
  let a ← j.getArr?.toOption
  return .arr (← a.mapM d)

structure Field where
  key : String
  optional : Bool
  decode : Decode

/-- Strict RPC parameter codec; the generated Zod objects use the default
    strip behavior for unknown keys. Inputs are JSON values on the wire. -/
def objectOf (fs : List Field) (j : Json) : Option Json := do
  let _ ← j.getObj?.toOption
  let fields ← fs.mapM fun f => do
    match (j.getObjVal? f.key).toOption with
    | none => if f.optional then some none else none
    | some v => return some (f.key, ← f.decode v)
  return Json.mkObj fields.reduceOption

def parameter (wire source : String) (optional : Bool) (d : Decode) : HttpRouting.Param :=
  ⟨wire,source,"strict",optional,fun j => (d j).map some⟩

end HarnessSecurity.CordisWire
