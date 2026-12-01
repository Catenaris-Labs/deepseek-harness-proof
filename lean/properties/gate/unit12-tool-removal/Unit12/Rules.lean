import Lean.Data.Json

/-! Independent judge for T1–T3 of `spec/gate/unit12-tool-removal.md` on the Host trace of
`evidence/shared/review-traces.e2e.ts`. It reads the operations and the observed
checkpoints and does not use the semantic model.

Fixture facts: the Session starts under Auto; call A uses the removable tool, B and C a
tool that stays registered; `remove` unloads A's tool and `withdraw` deactivates the
Host's shared Session projection service. Auto review depends on that service, so it
unloads with it and, as `packages/experimental/auto-review/README.md` states for any
unload while the Host runs, moves the live Auto Session to Full access. T4 (the stale
getter's exception) is observed only by the browser test. -/

open Lean

namespace Unit12.Rules

structure Input where
  ops : List String
  deriving FromJson

structure Checkpoint where
  preset : String
  slots : List String
  effects : List Nat
  registered : Bool
  projection : Bool
  disposed : Bool
  deriving FromJson

structure Answer where
  steps : List Checkpoint
  deriving FromJson

structure Expected where
  preset : String := "auto"
  slots : List String := ["idle", "idle", "idle"]
  effects : List Nat := [0, 0, 0]
  registered : Bool := true
  projection : Bool := true
  disposed : Bool := false

def slotOf (op : String) : Nat :=
  if op.endsWith "A" then 0 else if op.endsWith "B" then 1 else 2

def next (s : Expected) (op : String) : Expected :=
  let k := slotOf op
  if op == "remove" then
    -- T2: removing one tool plugin leaves the turn, the preset and the projection alive.
    { s with registered := false }
  else if op == "withdraw" then
    -- T3: the dependent AgentLoop is disposed; a pending review never lets its call run.
    { s with projection := false, disposed := true, preset := "danger-full-access",
             slots := s.slots.map fun st => if st == "review" then "cancelled" else st }
  else if op.startsWith "call" then { s with slots := s.slots.set k "review" }
  else if op.startsWith "allow" then
    -- T1: the dispatch re-resolves the tool; a removed binding is reported missing.
    if k == 0 && !s.registered then { s with slots := s.slots.set k "missing" }
    else { s with slots := s.slots.set k "ok", effects := s.effects.set k (s.effects.getD k 0 + 1) }
  else s

def run (s : Expected) : List String → List Checkpoint → Bool
  | [], [] => true
  | op :: ops, c :: cs =>
      let s' := next s op
      c.preset == s'.preset && c.slots == s'.slots && c.effects == s'.effects &&
        c.registered == s'.registered && c.projection == s'.projection && c.disposed == s'.disposed &&
        run s' ops cs
  | _, _ => false

def Spec (i : Input) (o : Answer) : Prop := run {} i.ops o.steps = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit12.Rules
