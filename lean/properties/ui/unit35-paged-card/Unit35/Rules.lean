import Lean.Data.Json

/-! Independent judge for C1–C3 of `spec/ui/unit35-paged-card.md` on the production
assembler and Chat view. It reads the pages delivered and the cards shown after each
page and does not use the semantic model. -/

open Lean

namespace Unit35.Rules

structure Call where
  seq : Nat
  turn : Nat
  step : Nat
  id : String
  name : String
  arg : String
  deriving FromJson

structure Payload where
  id : String
  failed : Bool
  values : List String
  deriving FromJson

structure Result where
  seq : Nat
  turn : Nat
  step : Nat
  sources : List Nat
  payload : Payload
  deriving FromJson

/-- One delivered entry: a declaration, a durable start, or a result. -/
inductive Entry where
  | declare (c : Call)
  | start (c : Call)
  | finish (r : Result) (recovered : Bool)

instance : FromJson Entry where
  fromJson? j := do
    if let .ok d := j.getObjVal? "declare" then return .declare (← d.getObjValAs? Call "call")
    if let .ok s := j.getObjVal? "start" then return .start (← s.getObjValAs? Call "call")
    let f ← j.getObjVal? "finish"
    let recovered := match f.getObjVal? "recovery" with
      | .ok (.str _) => true
      | _ => false
    return .finish (← f.getObjValAs? Result "result") recovered

structure Input where
  ops : List (List Entry)
  deriving FromJson

structure Card where
  turn : Nat
  name : String
  state : String
  id : String
  args : List String
  values : List String
  deriving FromJson, BEq

structure Answer where
  value : List (List Card)
  deriving FromJson

def sameOccurrence (c : Call) (r : Result) : Bool :=
  c.turn == r.turn && c.step == r.step && c.id == r.payload.id

/-- C2: a result's header is its durable start, named by the result's sources. Until
that start is loaded, a result written by cold recovery takes the declaration of its
own step, and an ordinary result shows no header. A result with no start takes the
declaration. No header is borrowed from another occurrence that reused the call ID. -/
def header (loaded : List Entry) (r : Result) (recovered : Bool) : Option Call :=
  let start := (loaded.filterMap fun | .start c => if r.sources.contains c.seq then some c else none | _ => none).head?
  let decl := (loaded.filterMap fun | .declare c => if sameOccurrence c r then some c else none | _ => none).head?
  if r.sources.isEmpty then decl
  else start <|> (if recovered then decl else none)

/-- C1 C3: one card per loaded result (an unknown header shows an empty name), in sequence order, with its own state and values. -/
def cards (loaded : List Entry) : List Card :=
  let results := loaded.filterMap fun | .finish r rec => some (r, rec) | _ => none
  let sorted := (results.toArray.qsort (fun a b => a.1.seq < b.1.seq)).toList
  sorted.map fun (r, rec) =>
    let h := header loaded r rec
    ⟨r.turn, (h.map (·.name)).getD "", if r.payload.failed then "error" else "ok", r.payload.id,
     (h.map (fun c => [c.arg])).getD [], r.payload.values⟩

def Spec (i : Input) (o : Answer) : Prop :=
  let loadedAfter := (List.range i.ops.length).map fun k => (i.ops.take (k + 1)).foldl (· ++ ·) []
  (o.value == loadedAfter.map cards) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit35.Rules
