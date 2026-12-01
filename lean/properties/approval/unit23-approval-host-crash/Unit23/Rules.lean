import Lean.Data.Json

/-! Independent judge for the window rule of `spec/approval/unit23-approval-host-crash.md`
on the gateway component: a reply prepared by an old window is valid only for the
event stream on which that window received the request. It reads the operations and
observed rows and does not use the semantic model. Approvals `a` and `b` are asked on
the first stream; `savedB` is the reply that stream's window prepared for `b`. -/

open Lean

namespace Unit23.Rules

structure Input where
  ops : List String
  deriving FromJson

structure Answer where
  value : List (List Bool)
  deriving FromJson

structure Expected where
  stream : Nat := 1
  a : Bool := false
  b : Bool := false

def next (s : Expected) (op : String) : Expected :=
  match op with
  | "renew" => { s with stream := s.stream + 1 }
  | "allowA" => { s with a := true }
  | "allowB" => { s with b := true }
  | _ => if s.stream == 1 then { s with b := true } else s

def run (s : Expected) : List String → List (List Bool) → Bool
  | [], [] => true
  | op :: ops, row :: rows => let s' := next s op; row == [s'.a, s'.b] && run s' ops rows
  | _, _ => false

def Spec (i : Input) (o : Answer) : Prop := run {} i.ops o.value = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit23.Rules

namespace Unit23.Rules

/-! ### Cold repair of approvals -/

structure Asked where
  id : String
  answer : Option Bool
  deriving FromJson

structure RepairInput where
  ops : List Asked
  deriving FromJson

structure RepairAnswer where
  value : List (String × String)
  deriving FromJson

/-- Every asked approval without a decision gets one `cancelled` decision with its
original ID, in order; a decided one keeps its decision and gets no second one. -/
def RepairSpec (i : RepairInput) (o : RepairAnswer) : Prop :=
  let asked := (i.ops.filter (·.answer.isNone)).map (·.id)
  let decided := (i.ops.filter (·.answer.isSome)).map (·.id)
  o.value = (asked.filter (!decided.contains ·)).map (·, "cancelled")

instance (i : RepairInput) (o : RepairAnswer) : Decidable (RepairSpec i o) := by unfold RepairSpec; infer_instance

end Unit23.Rules
