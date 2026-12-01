import Lean.Data.Json

/-! Independent judge for W1–W3 of `spec/approval/unit9-web-approval.md` on the
gateway component trace. It reads the operations and the observed checkpoints
and does not use the semantic model. W4 (the approved call writes its marker and
the turn continues) is observed only by the browser test. -/

open Lean

namespace Unit9.Rules

structure Input where
  ops : List String
  deriving FromJson

structure Checkpoint where
  online : Bool
  pending : Nat
  answerable : List Bool
  decisions : List (List String)
  deriving FromJson

structure Answer where
  steps : List Checkpoint
  deriving FromJson

/-- What the operations alone imply: which calls were asked, which are decided and how,
and whether a client is connected. Slots are `a` (index 0) and `b` (index 1). -/
structure Expected where
  online : Bool := true
  asked : List Bool := [false, false]
  decided : List (List String) := [[], []]

def slot (op : String) : Nat := if op.endsWith "A" then 0 else 1

def setAt {α} (xs : List α) (i : Nat) (x : α) : List α := xs.set i x

/-- W2 W3: a click decides only its own pending call, and only while connected.
A disconnect or reconnect never decides anything. -/
def next (s : Expected) (op : String) : Expected :=
  if op == "down" then { s with online := false }
  else if op == "up" then { s with online := true }
  else if op.startsWith "ask" then { s with asked := setAt s.asked (slot op) true }
  else
    let k := slot op
    if s.online && s.asked.getD k false && (s.decided.getD k []).isEmpty then
      { s with decided := setAt s.decided k [if op.startsWith "allow" then "allowed-once" else "rejected"] }
    else s

def pendingSlots (s : Expected) : List Nat :=
  [0, 1].filter fun k => s.asked.getD k false && (s.decided.getD k []).isEmpty

/-- W1 W2 W3 at one checkpoint. -/
def checkpointOk (s : Expected) (c : Checkpoint) : Bool :=
  let pend := pendingSlots s
  c.online == s.online && c.pending == pend.length && c.decisions == s.decided &&
    c.answerable.length == 2 &&
    -- W1: a shown request is still pending.
    ([0, 1].all fun k => !(c.answerable.getD k false) || pend.contains k) &&
    -- W1 W3: a connected page with pending requests can answer at least one.
    (!s.online || pend.isEmpty || [0, 1].any fun k => c.answerable.getD k false)

def run (s : Expected) : List String → List Checkpoint → Bool
  | [], [] => true
  | op :: ops, c :: cs => let s' := next s op; checkpointOk s' c && run s' ops cs
  | _, _ => false

def Spec (i : Input) (o : Answer) : Prop := run {} i.ops o.steps = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit9.Rules
