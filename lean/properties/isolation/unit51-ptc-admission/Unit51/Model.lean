import Model
import Lean.Data.Json

/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Unit51

attribute [local simp] Model.admitCallback

def canStart (confined available : Bool) := !confined || available

def belowLimits (count cap bytes next limit : Nat) := Model.admitCallback count cap bytes next limit

/-- Outstanding reservations are keyed by callback identity. A duplicate
    completion cannot release a different in-flight reservation. -/
structure Reservation where
  id : Nat
  bytes : Nat
  deriving DecidableEq

def usedBytes (pending : List Reservation) := (pending.map Reservation.bytes).sum

def reserve (cap limit : Nat) (pending : List Reservation) (r : Reservation) :=
  if pending.any (fun x => x.id == r.id) || !belowLimits pending.length cap (usedBytes pending) r.bytes limit
  then pending else r :: pending

def release (pending : List Reservation) (id : Nat) :=
  pending.filter (fun r => r.id != id)

structure PtcAdmissionTrace where
  spawns : Nat
  calls : List String
  outcome : String
  wireBytes : Option (Nat × Nat) := none
  deriving FromJson

def judge (mode : String) (t : PtcAdmissionTrace) : Option String := Id.run do
  let byteCase := ["exact-bytes","over-bytes","released-bytes"].contains mode
  if !byteCase && !["unavailable","one","two"].contains mode then return some "mode"
  let starts := canStart true (mode != "unavailable")
  let mut second := belowLimits 1 (if mode == "one" then 1 else 2) 1 1 512
  if byteCase then
    let charge := fun (arg : String) => (toJson ([arg] : List String)).compress.utf8ByteSize
    let first := charge (String.ofList (List.replicate 680 '甲'))
    let next := charge (String.ofList (List.replicate 682 '乙') ++ (if mode == "exact-bytes" then "xx" else "xxx"))
    if t.wireBytes != some (first, next) then return some "wire sizes"
    let released := mode == "released-bytes"
    let reservations := reserve 4 4096 [] ⟨0,first⟩
    let pending := if released then release reservations 0 else reservations
    second := (reserve 4 4096 pending ⟨1,next⟩).any (fun r => r.id == 1)
  if t.spawns != (if starts then 1 else 0) then return some "worker admission"
  if t.calls != (if !starts then [] else if second then ["first","second"] else ["first"]) then return some "binding admission"
  if t.outcome != (if !starts then "sandbox-unavailable" else if second then "success" else "protocol") then return some "settlement"
  return none

structure WorkerInput where
  available : Bool
  maxCalls : Nat
  maxBytes : Nat
  args : List String
  sequential : Bool
  deriving FromJson

def predict (i : WorkerInput) : Json := Id.run do
  let mut pending := []
  let mut accepted : List Nat := []
  let starts := canStart true i.available
  if starts then
    for (text, id) in i.args.zipIdx do
      let bytes := (toJson [text]).compress.utf8ByteSize
      let reserved := reserve i.maxCalls i.maxBytes pending ⟨id,bytes⟩
      if !(reserved.any fun r => r.id == id) then break
      accepted := accepted ++ [id]
      pending := if i.sequential then release reserved id else reserved
  return Json.mkObj [("spawns", toJson (if starts then 1 else 0)), ("accepted", toJson accepted),
    ("outcome", toJson (if !starts then "sandbox-unavailable" else if accepted.length == i.args.length then "success" else "protocol"))]

inductive BindingOp | enter (id : Nat) | resolve (id : Nat)
  deriving FromJson

structure BindingScript where
  args : List String
  ops : List BindingOp
  deriving FromJson

def bindingSteps (s : BindingScript) : List Json := Id.run do
  let mut pending : List Reservation := []
  let mut rows := []
  for op in s.ops do
    match op with
    | .enter id =>
      if let some arg := s.args[id]? then
        pending := reserve 2 4096 pending ⟨id, (toJson [arg]).compress.utf8ByteSize⟩
    | .resolve id => pending := release pending id
    rows := rows ++ [Json.mkObj [("pending", toJson pending.length), ("bytes",toJson (usedBytes pending)),
      ("labels",toJson (pending.map Reservation.id).mergeSort)]]
  return rows

inductive CallbackOp | enter (r : Reservation) | release (id : Nat)

def reservationsStep (cap limit : Nat) (s : List Reservation) : CallbackOp → List Reservation
  | .enter r => reserve cap limit s r | .release id => release s id

def pairs (s : List Reservation) := s.map (fun r => (r.id,r.bytes))

end Unit51
