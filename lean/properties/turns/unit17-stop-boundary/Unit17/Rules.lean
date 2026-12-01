import Lean.Data.Json

/-! Independent judge for S1 and S2 of `spec/turns/unit17-stop-boundary.md` on the
tool-pipeline component trace. It reads the operations and observed checkpoints and
does not use the semantic model. The fixture holds one call at the policy hook until
`allow`, at the execution wrapper until `enter` and in its body until `finish`;
`stop` cancels the call. A tool that ignores cancellation after its body started is
outside these rules (stated in the rule file). -/

open Lean

namespace Unit17.Rules

structure Input where
  ops : List String
  deriving FromJson

structure Checkpoint where
  wrapper : Bool
  writes : Nat
  aborted : Bool
  result : Option String
  deriving FromJson

structure Answer where
  steps : List Checkpoint
  deriving FromJson

structure Expected where
  stopped : Bool := false
  allowed : Bool := false
  stoppedBeforeAllow : Bool := false
  stoppedBeforeBody : Bool := false
  wrapperSeen : Bool := false
  bodySeen : Bool := false
  result : Option String := none
  ok : Bool := true

def released (ops : List String) : Bool := ["allow", "enter", "finish"].all ops.contains

/-- Check one checkpoint against what the operations so far allow, and remember it. -/
def step (s : Expected) (op : String) (c : Checkpoint) : Expected :=
  let stopped := s.stopped || op == "stop"
  -- S1: before the body starts, the tool has not started.
  let beforeAllow := s.stoppedBeforeAllow || (op == "stop" && !s.allowed)
  let beforeBody := s.stoppedBeforeBody || (op == "stop" && c.writes == 0)
  let s := { s with stopped := stopped, stoppedBeforeAllow := beforeAllow,
                    stoppedBeforeBody := beforeBody, allowed := s.allowed || op == "allow" }
  let ok :=
    c.aborted == stopped && c.writes ≤ 1 &&
    -- The body runs inside the execution wrapper, and both are monotone.
    (c.writes == 0 || c.wrapper) && (!s.wrapperSeen || c.wrapper) && (!s.bodySeen || c.writes == 1) &&
    -- S1: a call stopped before dispatch never reaches its wrapper or body.
    (!s.stoppedBeforeAllow || !c.wrapper) &&
    (!s.stoppedBeforeBody || c.writes == 0) &&
    (!s.stoppedBeforeBody || c.result.isNone || c.result == some "ABORTED_BEFORE_DISPATCH") &&
    -- A settled result does not change.
    (s.result.isNone || c.result == s.result)
  { s with wrapperSeen := c.wrapper, bodySeen := c.writes == 1, result := c.result, ok := s.ok && ok }

def Spec (i : Input) (o : Answer) : Prop :=
  o.steps.length == i.ops.length &&
  (let final := (i.ops.zip o.steps).foldl (fun s (op, c) => step s op c) {}
   final.ok &&
     -- Without a stop, the released call completes successfully.
     (final.stopped || !released i.ops || final.result == some "ok") &&
     -- S1: a stopped call that never started settles once everything is released.
     (!final.stoppedBeforeBody || !released i.ops || final.result == some "ABORTED_BEFORE_DISPATCH")) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit17.Rules
