import Lean.Data.Json

/-! Independent judges for Q1–Q5 of `spec/turns/unit14-queue-claim.md`.
They read the raw inputs and observations and do not use the semantic model.

`claims`: one inbox with steered (`next-step`) and ordinary (`next-turn`) input
claimed at a sequence of step or turn boundaries.
`changes`: the queue controller and the consumer on one running session whose
`next-turn` holds `target`, `next-one` and `next-two`. -/

open Lean

namespace Unit14.Rules

/-! ### Claims -/

structure ClaimInput where
  steered : List String
  ordinary : List String
  turnBoundary : List Bool
  deriving FromJson

/-- The claimed batches, then the remaining `next-step` and `next-turn`. -/
structure ClaimAnswer where
  value : List (List (List String))
  deriving FromJson

/-- Q4 Q5: a turn boundary claims all of `next-step` then the first of `next-turn`;
a step boundary claims only `next-step`. -/
def claims (i : ClaimInput) : List (List String) × List String × List String :=
  i.turnBoundary.foldl (fun (batches, step, turn) atTurn =>
    let batch := step ++ (if atTurn then turn.take 1 else [])
    (batches ++ [batch], [], if atTurn then turn.drop 1 else turn)) ([], i.steered, i.ordinary)

def ClaimSpec (i : ClaimInput) (o : ClaimAnswer) : Prop :=
  let (batches, step, turn) := claims i
  o.value == [batches, [step, turn]]

instance (i : ClaimInput) (o : ClaimAnswer) : Decidable (ClaimSpec i o) := by
  unfold ClaimSpec; infer_instance

/-! ### Queue changes -/

structure ChangeInput where
  ops : List String
  deriving FromJson

structure Snapshot where
  receipt : String
  turn : List (List String)
  step : List (List String)
  claimed : List (List String)
  deriving FromJson

structure ChangeAnswer where
  value : List Snapshot
  deriving FromJson

/-- Rows are `[id, text]`. -/
structure Queue where
  turn : List (List String) := [["target", "original"], ["next-one", "next-one"], ["next-two", "next-two"]]
  step : List (List String) := []
  claimed : List (List String) := []

def isTarget (row : List String) : Bool := row.head? == some "target"
def edited (row : List String) : List String := if isTarget row then ["target", "edited"] else row

def notFound : String := "session/queue-item-not-found"

/-- The next queue and the receipts the rules allow. -/
def change (q : Queue) (op : String) : Queue × List String :=
  let pending := q.turn.any isTarget || q.step.any isTarget
  match op with
  | "turn" =>
      -- Q4 Q5: next-step first, then one queued turn.
      let batch := q.step ++ q.turn.take 1
      ({ turn := q.turn.drop 1, step := [], claimed := q.claimed ++ batch }, ["claim"])
  | "step" => ({ q with step := [], claimed := q.claimed ++ q.step }, ["claim"])
  | "edit" =>
      -- Q1 Q2: an unclaimed message is replaced in place; a claimed or removed one is not found.
      if pending then ({ q with turn := q.turn.map edited, step := q.step.map edited }, ["accepted"])
      else (q, [notFound])
  | "remove" =>
      -- Q1 Q3
      if pending then ({ q with turn := q.turn.filter (!isTarget ·), step := q.step.filter (!isTarget ·) }, ["accepted"])
      else (q, [notFound])
  | _ =>
      -- Q4: steering moves a message still in next-turn to next-step.
      -- Q14a: a message already in next-step is left in place; its receipt is not documented.
      if q.turn.any isTarget then
        ({ q with turn := q.turn.filter (!isTarget ·), step := q.step ++ q.turn.filter isTarget }, ["accepted"])
      else if pending then (q, ["accepted", "session/steer-unavailable", notFound])
      else (q, [notFound])

def run (q : Queue) : List String → List Snapshot → Bool
  | [], [] => true
  | op :: ops, s :: ss =>
      let (q', receipts) := change q op
      receipts.contains s.receipt && s.turn == q'.turn && s.step == q'.step && s.claimed == q'.claimed &&
        run q' ops ss
  | _, _ => false

def ChangeSpec (i : ChangeInput) (o : ChangeAnswer) : Prop := run {} i.ops o.value = true

instance (i : ChangeInput) (o : ChangeAnswer) : Decidable (ChangeSpec i o) := by
  unfold ChangeSpec; infer_instance

end Unit14.Rules
