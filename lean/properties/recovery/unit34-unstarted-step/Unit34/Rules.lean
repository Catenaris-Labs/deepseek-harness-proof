import Lean.Data.Json

/-! Independent judge for F1–F3 of `spec/recovery/unit34-unstarted-step.md` on the
production fork seed and Chat assembly. It does not use the semantic model. Each
declared call `i` sits in its own step with a declaration, a durable start and a
result; the fork inherits the parent log through `boundary`. -/

open Lean

namespace Unit34.Rules

structure Call where
  seq : Nat
  turn : Nat
  step : Nat
  id : String
  name : String
  arg : String
  deriving FromJson

structure Payload where
  values : List String
  deriving FromJson

structure Settled where
  seq : Nat
  payload : Payload
  deriving FromJson

structure Input where
  declarations : List Call
  starts : List Call
  settled : List Settled
  boundary : Nat
  deriving FromJson

structure Repair where
  seq : Nat
  turn : Nat
  step : Nat
  id : String
  sources : List Nat
  code : String
  deriving FromJson

/-- A card is the array `[callId, name, args, state, values]`. -/
structure Card where
  id : String
  name : String
  args : List String
  state : String
  values : List String
  deriving BEq

instance : FromJson Card where
  fromJson? j := do
    let arr ← j.getArr?
    if h : arr.size = 5 then
      return ⟨← fromJson? arr[0], ← fromJson? arr[1], ← fromJson? arr[2], ← fromJson? arr[3], ← fromJson? arr[4]⟩
    else throw "a card has five fields"

structure Answer where
  marker : Nat
  repairs : List Repair
  cards : List Card
  deriving FromJson

def Spec (i : Input) (o : Answer) : Prop :=
  let calls := (i.declarations.zip i.starts).zip i.settled
  let inPrefix := fun (s : Nat) => s ≤ i.boundary
  -- F2: which calls the seed must close, and how.
  let expected := calls.filterMap fun ((d, s), r) =>
    if !inPrefix d.seq || inPrefix r.seq then none
    else if inPrefix s.seq then some (d, "TOOL_OUTCOME_UNKNOWN", [s.seq])
    else some (d, "TOOL_NOT_STARTED", [])
  -- F3: one card per result in the child, header from the same step.
  let cards := calls.filterMap fun ((d, s), r) =>
    if !inPrefix d.seq then none
    else if inPrefix r.seq then some (Card.mk d.id s.name [s.arg] "ok" r.payload.values)
    else if inPrefix s.seq then some (Card.mk d.id s.name [s.arg] "error" [])
    else some (Card.mk d.id d.name [d.arg] "error" [])
  (-- F1: the marker directly follows the inherited prefix.
   o.marker == i.boundary + 1 &&
   o.repairs.length == expected.length &&
   (o.repairs.zip expected).all (fun (r, (d, code, sources)) =>
      r.seq > o.marker && r.turn == d.turn && r.step == d.step && r.id == d.id &&
      r.code == code && r.sources == sources) &&
   o.cards == cards) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit34.Rules
