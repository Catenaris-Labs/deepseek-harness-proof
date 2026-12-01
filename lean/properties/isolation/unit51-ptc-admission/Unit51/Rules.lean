import Lean.Data.Json

/-! Independent judge for A1–A5 of `spec/isolation/unit51-ptc-admission.md` on the PTC
admission observation of `evidence/isolation/unit51-ptc-admission/ptc-admission.spec.ts`.
It reads the case and the observation and does not use the semantic model.

Fixture facts: the admission cases issue `first` and `second` together, with
`maxPendingCalls` 1 (`one`) or 2; `first` holds until released. The byte cases issue
two arguments of 2,044 and 2,052 or 2,053 wire bytes against a 4,096-byte budget,
together or one after the other. The overlap cases hold `alpha` (9 wire bytes) and
`长一点` (13) and finish slot `first` first; a third call `third` runs afterwards. -/

open Lean

namespace Unit51.Rules

abbrev Input := Json
abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def nat (n : Nat) : Json := toJson n
def nats (xs : List Nat) : Json := Json.arr (xs.map nat).toArray
def yes : Json := toJson true
def no : Json := toJson false

def sample (pending bytes : Nat) (labels : List Nat) : Json :=
  Json.mkObj [("pending", nat pending), ("bytes", nat bytes), ("labels", nats labels)]

/-- A5: each held callback reserves one slot and its own bytes until it ends. -/
def samples (first : Nat) : Json :=
  let other := 1 - first
  let bytesOf (k : Nat) := if k == 0 then 9 else 13
  Json.arr #[sample 1 9 [0], sample 2 22 [0, 1], sample 2 22 [0, 1],
    sample 1 (bytesOf other) [other], sample 1 (bytesOf other) [other], sample 0 0 [], sample 1 9 [2], sample 0 0 []]

def Spec (i : Input) (o : Answer) : Prop :=
  let group := (i.getObjValAs? String "group").toOption.getD ""
  let mode := (i.getObjValAs? String "mode").toOption.getD ""
  let refused := get o "outcome" == Json.str "protocol" && get o "limitReported" == yes
  let fine := get o "outcome" == Json.str "success" && get o "limitReported" == no
  (if group == "admission" then
    get o "confines" == nat 1 && get o "confinedHeap" == yes &&
    (if mode == "unavailable" then
      -- A1
      get o "spawns" == nat 0 && get o "accepted" == nats [] && get o "outcome" == Json.str "sandbox-unavailable" &&
        get o "spawnedHeap" == Json.null
    else
      -- A2 A3
      get o "spawns" == nat 1 && get o "spawnedHeap" == yes && get o "sandboxExec" == yes &&
        if mode == "one" then get o "accepted" == nats [0] && refused else get o "accepted" == nats [0, 1] && fine)
  else if group == "bytes" then
    -- A4
    get o "spawns" == nat 1 && get o "sandboxExec" == yes &&
      get o "wireBytes" == nats [2044, if mode == "exact-bytes" then 2052 else 2053] &&
      if mode == "over-bytes" then get o "accepted" == nats [0] && refused else get o "accepted" == nats [0, 1] && fine
  else
    let first := (i.getObjValAs? Nat "first").toOption.getD 0
    get o "samples" == samples first &&
      get o "pair" == Json.mkObj [("error", Json.null), ("value", Json.arr #[Json.str "alpha", Json.str "长一点"])] &&
      get o "next" == Json.mkObj [("error", Json.null), ("value", Json.str "third")]) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit51.Rules
