import Lean.Data.Json

/-! Independent judge for R1–R4 of `spec/approval/unit11-auto-review-reload.md` on the
Host trace of `evidence/shared/review-traces.e2e.ts`. It reads the operations and the
observed checkpoints and does not use the semantic model.

Fixture facts: the Session starts in Full access (`danger-full-access`) with Auto review
loaded; every call uses a tool that needs no approval; `lateA` delivers the first loaded
instance's allow after its review was cancelled. Slots are A, B, C. -/

open Lean

namespace Unit11.Rules

structure Input where
  ops : List String
  deriving FromJson

structure Checkpoint where
  preset : String
  slots : List String
  effects : List Nat
  mounted : Bool
  generation : Nat
  deriving FromJson

structure Answer where
  steps : List Checkpoint
  deriving FromJson

structure Expected where
  preset : String := "danger-full-access"
  slots : List String := ["idle", "idle", "idle"]
  effects : List Nat := [0, 0, 0]
  mounted : Bool := true
  generation : Nat := 0

def slotOf (op : String) : Nat :=
  if op.endsWith "A" then 0 else if op.endsWith "B" then 1 else 2

def Expected.run (s : Expected) (k : Nat) : Expected :=
  { s with slots := s.slots.set k "ok", effects := s.effects.set k (s.effects.getD k 0 + 1) }

def next (s : Expected) (op : String) : Expected :=
  let k := slotOf op
  if op == "auto" then
    -- Auto is selectable only while its integration is loaded.
    if s.mounted then { s with preset := "auto" } else s
  else if op == "unload" then
    -- R1: live Auto Sessions move to Full access. R2: pending reviews are cancelled.
    { s with mounted := false, preset := if s.preset == "auto" then "danger-full-access" else s.preset,
             slots := s.slots.map fun st => if st == "review" then "cancelled" else st }
  else if op == "load" then
    -- R1: reloading restores the option only. R4: a new instance replaces the old one.
    { s with mounted := true, generation := s.generation + 1 }
  else if op == "lateA" then
    -- R2: the retired instance's late allow dispatches nothing.
    s
  else if op.startsWith "call" then
    -- R3: Full access handles the call normally; Auto reviews it first.
    if s.preset == "auto" && s.mounted then { s with slots := s.slots.set k "review" } else s.run k
  else if op.startsWith "allow" then s.run k
  else s

def run (s : Expected) : List String → List Checkpoint → Bool
  | [], [] => true
  | op :: ops, c :: cs =>
      let s' := next s op
      c.preset == s'.preset && c.slots == s'.slots && c.effects == s'.effects &&
        c.mounted == s'.mounted && c.generation == s'.generation && run s' ops cs
  | _, _ => false

def Spec (i : Input) (o : Answer) : Prop := run {} i.ops o.steps = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit11.Rules
