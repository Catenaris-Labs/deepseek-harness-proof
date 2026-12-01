import Unit51.Model

/-! The semantic model's prediction of the PTC admission observation. Spawns, admitted
callbacks and outcomes come from `predict`; the overlapping counters from
`bindingSteps`. The sandbox wraps every started Worker and passes the heap limit on;
the byte budget counts each argument as its JSON-encoded UTF-8 bytes. -/

open Lean

namespace Unit51

def repeatChar (c : Char) (n : Nat) : String := String.mk (List.replicate n c)

def wire (s : String) : Nat := (toJson [s]).compress.utf8ByteSize

def worker (available : Bool) (maxCalls maxBytes : Nat) (args : List String) (sequential : Bool) : Json :=
  match (fromJson? (Json.mkObj [("available", toJson available), ("maxCalls", toJson maxCalls),
      ("maxBytes", toJson maxBytes), ("args", toJson args), ("sequential", toJson sequential)]) :
      Except String WorkerInput) with
  | .ok i => predict i
  | .error _ => Json.null

def observe (i : Json) : Json := Id.run do
  let group := (i.getObjValAs? String "group").toOption.getD ""
  let mode := (i.getObjValAs? String "mode").toOption.getD ""
  if group == "admission" then
    let available := mode != "unavailable"
    let plan := worker available (if mode == "one" then 1 else 2) 134217728 ["first", "second"] false
    return plan.mergeObj (Json.mkObj [("confines", toJson (1 : Nat)), ("confinedHeap", toJson true),
      ("spawnedHeap", if available then toJson true else Json.null),
      ("sandboxExec", if available then toJson true else Json.null),
      ("limitReported", toJson (plan.getObjValD "outcome" == toJson "protocol"))])
  if group == "bytes" then
    let first := repeatChar '甲' 680
    let second := repeatChar '乙' 682 ++ (if mode == "exact-bytes" then "xx" else "xxx")
    let plan := worker true 4 4096 [first, second] (mode == "released-bytes")
    return plan.mergeObj (Json.mkObj [("sandboxExec", toJson true), ("wireBytes", toJson [wire first, wire second]),
      ("limitReported", toJson (plan.getObjValD "outcome" == toJson "protocol"))])
  let first := (i.getObjValAs? Nat "first").toOption.getD 0
  let ops := [Json.mkObj [("enter", Json.mkObj [("id", toJson (0 : Nat))])], Json.mkObj [("enter", Json.mkObj [("id", toJson (1 : Nat))])],
    Json.mkObj [("resolve", Json.mkObj [("id", toJson (2 : Nat))])], Json.mkObj [("resolve", Json.mkObj [("id", toJson first)])],
    Json.mkObj [("resolve", Json.mkObj [("id", toJson first)])], Json.mkObj [("resolve", Json.mkObj [("id", toJson (1 - first))])],
    Json.mkObj [("enter", Json.mkObj [("id", toJson (2 : Nat))])], Json.mkObj [("resolve", Json.mkObj [("id", toJson (2 : Nat))])]]
  let labels := ["alpha", "长一点", "third"]
  let some script := (fromJson? (Json.mkObj [("args", toJson labels), ("ops", toJson ops)]) :
    Except String BindingScript).toOption | return Json.null
  return Json.mkObj [("samples", toJson (bindingSteps script)),
    ("pair", Json.mkObj [("error", Json.null), ("value", toJson ["alpha", "长一点"])]),
    ("next", Json.mkObj [("error", Json.null), ("value", toJson "third")])]

end Unit51
