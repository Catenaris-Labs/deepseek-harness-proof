import Lean.Data.Json

/-! Independent judge for K1–K3 of `spec/agents/unit29-sibling-cancel.md` on the tool
pipeline component: two running calls in sessions `A` and `B` share one call ID; a
`stop` cancels one session's call and a `finish` releases one body with its value. It
reads the operations and observed results and does not use the semantic model. -/

open Lean

namespace Unit29.Rules

structure Op where
  label : String
  action : String
  value : String
  deriving FromJson

structure Input where
  ops : List Op
  deriving FromJson

structure Notice where
  sender : String
  reason : String
  values : List String
  deriving FromJson

structure Answer where
  value : List (List Notice)
  deriving FromJson

/-- The result of one finished body. K2: a stopped call is aborted; whether the aborted
result keeps the body's value is not documented. K1 K3: an unstopped call completes
with its own value, and no result carries the other session's value. -/
def resultOk (stopped : Bool) (op : Op) (n : Notice) : Bool :=
  n.sender == op.label &&
    (if stopped then n.reason == "aborted" && n.values.all (· == op.value)
     else n.reason == "completed" && n.values == [op.value])

def run (stopped : List String) (seen : Nat) : List Op → List (List Notice) → Bool
  | [], [] => true
  | op :: ops, row :: rows =>
      if op.action == "stop" then
        row.length == seen && run (stopped ++ [op.label]) seen ops rows
      else
        row.length == seen + 1 &&
          (match row.getLast? with
           | some n => resultOk (stopped.contains op.label) op n
           | none => false) &&
          run stopped (seen + 1) ops rows
  | _, _ => false

def Spec (i : Input) (o : Answer) : Prop := run [] 0 i.ops o.value = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit29.Rules
