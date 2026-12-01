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
