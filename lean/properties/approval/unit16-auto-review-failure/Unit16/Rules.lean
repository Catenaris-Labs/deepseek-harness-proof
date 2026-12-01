import Lean.Data.Json

/-! Independent judge for F1–F3 of `spec/approval/unit16-auto-review-failure.md` on the
Host trace of `evidence/shared/review-traces.e2e.ts`. It reads the operations and the
observed checkpoints and does not use the semantic model.

Fixture facts: the Session is in Auto, whose approval policy is `ask`; `never` pins the
`never` policy. `timeoutA`, `providerA`, `malformedA` and `protocolA` are the reviewer's
technical failures (timeout, provider error, unparsable text, an allow outside the
risk/decision protocol). Slots are A and B. -/

open Lean

namespace Unit16.Rules

structure Input where
  ops : List String
  deriving FromJson

structure Checkpoint where
  policy : String
  reviewed : List String
  slots : List String
  effects : List Nat
  results : List String
  asked : List String
  answers : List (String × String)
  deriving FromJson

structure Answer where
  steps : List Checkpoint
  deriving FromJson

structure Expected where
  policy : String := "ask"
  reviewed : List String := []
  slots : List String := ["idle", "idle"]
  effects : List Nat := [0, 0]
  results : List String := []
  asked : List String := []
  answers : List (String × String) := []

def labelOf (op : String) : String := if op.endsWith "A" then "A" else "B"
def slotOf (op : String) : Nat := if op.endsWith "A" then 0 else 1

/-- A call reaches its result with a final status. -/
def Expected.finish (s : Expected) (op : String) (status : String) : Expected :=
  { s with slots := s.slots.set (slotOf op) status, results := s.results ++ [labelOf op] }

def Expected.execute (s : Expected) (op : String) : Expected :=
  let k := slotOf op
  { (s.finish op "ok") with effects := s.effects.set k (s.effects.getD k 0 + 1) }

def failures : List String := ["timeoutA", "providerA", "malformedA", "protocolA"]

def next (s : Expected) (op : String) : Expected :=
  if op == "never" then { s with policy := "never" }
  -- F3: every call has its own review request.
  else if op.startsWith "call" then
    { s with reviewed := s.reviewed ++ [labelOf op], slots := s.slots.set (slotOf op) "review" }
  -- F1: a technical failure ends the call without running it or asking a human.
  else if failures.contains op then s.finish op "AUTO_REVIEW_FAILED"
  -- F2: under `ask` a valid denial asks a human about this call; under `never` it is final.
  else if op.startsWith "deny" then
    if s.policy == "ask" then { s with slots := s.slots.set (slotOf op) "human", asked := s.asked ++ [labelOf op] }
    else s.finish op "AUTO_REVIEW_DENIED"
  else if op.startsWith "humanAllow" then
    { s.execute op with answers := s.answers ++ [(labelOf op, "allowed-once")] }
  else if op.startsWith "humanDeny" then
    { s.finish op "APPROVAL_REJECTED" with answers := s.answers ++ [(labelOf op, "rejected")] }
  else if op.startsWith "allow" then s.execute op
  else s

def run (s : Expected) : List String → List Checkpoint → Bool
  | [], [] => true
  | op :: ops, c :: cs =>
      let s' := next s op
      c.policy == s'.policy && c.reviewed == s'.reviewed && c.slots == s'.slots && c.effects == s'.effects &&
        c.results == s'.results && c.asked == s'.asked && c.answers == s'.answers && run s' ops cs
  | _, _ => false

def Spec (i : Input) (o : Answer) : Prop := run {} i.ops o.steps = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit16.Rules
