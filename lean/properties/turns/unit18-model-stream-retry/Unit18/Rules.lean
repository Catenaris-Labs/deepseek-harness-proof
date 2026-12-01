import Lean.Data.Json

/-! Independent judge for M3 of `spec/turns/unit18-model-stream-retry.md` on the
retry-plugin component trace, with the retry contract of `llm-retry/README.md`.
It reads the operations and observed checkpoints and does not use the semantic
model. Only `TRANSPORT` is eligible; each wait lasts one `tick`.

Q18a: the README bounds retries by a finite budget without saying whether the
budget is per step or per turn. `perStep` resets it at every new step. -/

open Lean

namespace Unit18.Rules

structure Input where
  budget : Nat
  ops : List String
  deriving FromJson

structure Checkpoint where
  scheduled : List (List Nat)
  started : List (List Nat)
  outcomes : List String
  deriving FromJson

structure Answer where
  steps : List Checkpoint
  deriving FromJson

structure Expected where
  step : Nat := 1
  used : Nat := 0
  waiting : Option (List Nat) := none
  cancelled : Bool := false
  scheduled : List (List Nat) := []
  started : List (List Nat) := []
  outcomes : List String := []

def next (perStep : Bool) (budget : Nat) (s : Expected) (op : String) : Expected :=
  match op with
  | "nextStep" => { s with step := s.step + 1, used := if perStep then 0 else s.used }
  | "tick" =>
      -- The wait completes: `llm/retry-started` precedes the retry.
      match s.waiting with
      | some r => { s with waiting := none, started := s.started ++ [r], outcomes := s.outcomes ++ ["retry"] }
      | none => s
  | "stop" =>
      -- Cancellation aborts an active wait; no retry starts.
      match s.waiting with
      | some _ => { s with waiting := none, cancelled := true, outcomes := s.outcomes ++ ["cancelled"] }
      | none => { s with cancelled := true }
  | code =>
      -- An eligible failure within the budget is durable (`llm/retry`) before its wait;
      -- an ineligible code or an exhausted budget delegates downstream.
      if code == "transport" && s.used < budget && !s.cancelled then
        let r := [s.step, s.used + 1]
        { s with used := s.used + 1, waiting := some r, scheduled := s.scheduled ++ [r] }
      else { s with outcomes := s.outcomes ++ [if s.cancelled then "cancelled" else "fallback"] }

def run (perStep : Bool) (budget : Nat) (s : Expected) : List String → List Checkpoint → Bool
  | [], [] => true
  | op :: ops, c :: cs =>
      let s' := next perStep budget s op
      c.scheduled == s'.scheduled && c.started == s'.started && c.outcomes == s'.outcomes &&
        run perStep budget s' ops cs
  | _, _ => false

def Spec (perStep : Bool) (i : Input) (o : Answer) : Prop := run perStep i.budget {} i.ops o.steps = true

instance (perStep : Bool) (i : Input) (o : Answer) : Decidable (Spec perStep i o) := by
  unfold Spec; infer_instance

end Unit18.Rules
