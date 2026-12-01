import Lean.Data.Json

/-! Independent judge for P1–P3 of `spec/approval/unit52-ptc-child-consent.md` on the
approval gateway. It does not use the semantic model. `retiredChild` answers an
approval that was settled before the parent was asked. -/

open Lean

namespace Unit52.Rules

structure Input where
  ops : List String
  deriving FromJson

structure Row where
  acknowledged : Bool
  changed : Bool
  pending : Nat
  decisions : List (String × Bool)
  deriving FromJson

structure Answer where
  value : List Row
  deriving FromJson

structure Approvals where
  parent : Option Bool := none
  child : Option Bool := none
  childAsked : Bool := false

def decisions (a : Approvals) : List (String × Bool) :=
  (a.parent.map (fun d => [("parent", d)])).getD [] ++ (a.child.map (fun d => [("child", d)])).getD []

def pendingCount (a : Approvals) : Nat :=
  (if a.parent.isNone then 1 else 0) + (if a.childAsked && a.child.isNone then 1 else 0)

/-- The next approvals and whether this reply must change a decision. -/
def next (a : Approvals) (op : String) : Approvals × Bool :=
  let allow := op.endsWith "Allow"
  if op.startsWith "parent" then
    -- P1: an allowed parent asks the child separately. P2: decided once.
    if a.parent.isNone then ({ a with parent := some allow, childAsked := allow }, true) else (a, false)
  else if op.startsWith "child" then
    if a.childAsked && a.child.isNone then ({ a with child := some allow }, true) else (a, false)
  else (a, false)  -- P3: a settled approval stays settled.

def run (a : Approvals) : List String → List Row → Bool
  | [], [] => true
  | op :: ops, r :: rs =>
      let (a', changed) := next a op
      r.changed == changed && r.pending == pendingCount a' && r.decisions == decisions a' && run a' ops rs
  | _, _ => false

def Spec (i : Input) (o : Answer) : Prop := run {} i.ops o.value = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit52.Rules
