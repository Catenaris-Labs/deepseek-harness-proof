import Lean.Data.Json

/-! Independent judge for A1–A3 of `spec/approval/unit10-auto-review-switch.md` on the
Host trace of `evidence/shared/review-traces.e2e.ts`, with the Auto review contract of
`packages/experimental/auto-review/README.md`: a denied review asks the user. It reads the
operations and observed checkpoints and does not use the semantic model.

Fixture facts: call A always asks a human first; B and C use a tool that needs no
approval, so under Workspace Write they run at once. Slots are A, B, C. -/

open Lean

namespace Unit10.Rules

structure Input where
  ops : List String
  deriving FromJson

structure Checkpoint where
  preset : String
  slots : List String
  effects : List Nat
  deriving FromJson

structure Answer where
  steps : List Checkpoint
  deriving FromJson

structure Expected where
  preset : String := "workspace-write"
  slots : List String := ["idle", "idle", "idle"]
  effects : List Nat := [0, 0, 0]

def slotOf (op : String) : Nat :=
  if op == "first" || op.endsWith "A" then 0 else if op.endsWith "B" then 1 else 2

def Expected.set (s : Expected) (k : Nat) (status : String) : Expected := { s with slots := s.slots.set k status }

/-- A4: an executed call has exactly its own effect. -/
def Expected.run (s : Expected) (k : Nat) : Expected :=
  { s with slots := s.slots.set k "ok", effects := s.effects.set k (s.effects.getD k 0 + 1) }

def next (s : Expected) (op : String) : Expected :=
  let k := slotOf op
  if op == "auto" then
    -- A1: switching changes the preset only; a pending approval keeps waiting.
    { s with preset := "auto" }
  else if op == "first" then s.set k "human"
  else if op.startsWith "call" then
    -- A2: under Auto a later call is reviewed before it may run.
    if s.preset == "auto" then s.set k "review" else s.run k
  else if op.startsWith "human" then s.run k
  else if op.startsWith "allow" then s.run k
  else if op.startsWith "deny" then s.set k "human"
  else if op == "stopB" then
    -- A3: an explicit stop wins over the late allow; the call never runs.
    s.set k "cancelled"
  else s

def run (s : Expected) : List String → List Checkpoint → Bool
  | [], [] => true
  | op :: ops, c :: cs =>
      let s' := next s op
      c.preset == s'.preset && c.slots == s'.slots && c.effects == s'.effects && run s' ops cs
  | _, _ => false

def Spec (i : Input) (o : Answer) : Prop := run {} i.ops o.steps = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit10.Rules
