import Lean.Data.Json

/-! Independent judge for D1–D4 of `spec/turns/unit13-prompt-dedup.md` on the
admission component trace. It reads the operations and observed checkpoints and
does not use the semantic model. Slot `a` always submits request ID `a`; slot `b`
submits `a` when `sameId` holds and `b` otherwise. -/

open Lean

namespace Unit13.Rules

structure Input where
  sameId : Bool
  ops : List String
  deriving FromJson

structure Checkpoint where
  result : String
  queue : List String
  insertions : List Nat
  claims : List Nat
  deriving FromJson

structure Answer where
  steps : List Checkpoint
  deriving FromJson

/-- What the rules imply: request IDs admitted so far, the queue of admitted
messages by request ID, and how often each ID was inserted and claimed. -/
structure Expected where
  admitted : List String := []
  queue : List String := []
  inserted : List Nat := [0, 0]
  claimed : List Nat := [0, 0]

def index (id : String) : Nat := if id == "a" then 0 else 1
def bump (xs : List Nat) (id : String) : List Nat := xs.modify (index id) (· + 1)

/-- D1 D2 D3: a valid submission inserts its request ID once; a later valid
submission with an admitted ID is answered as accepted without a new insertion. -/
def admit (s : Expected) (id : String) : Expected :=
  if s.admitted.contains id then s
  else { s with admitted := s.admitted ++ [id], queue := s.queue ++ [id], inserted := bump s.inserted id }

def removeFirst (id : String) : List String → List String
  | [] => []
  | x :: xs => if x == id then xs else x :: removeFirst id xs

/-- One operation: the next state and the results the rules allow at that step.
With `strict`, D4 governs every submission with an invalid attachment, including a
retry under an admitted request ID; otherwise D2's replayed acceptance is also allowed. -/
def next (strict : Bool) (i : Input) (s : Expected) (op : String) : Expected × List String :=
  let id := if op.endsWith "B" && !i.sameId then "b" else "a"
  if op.startsWith "begin" then
    -- The fixture holds content preparation open; the request may also be answered at once.
    (s, ["preparing", "accepted"])
  else if op.startsWith "finish" || op == "retryA" then (admit s id, ["accepted"])
  else if op == "invalidA" then
    -- D4: an invalid submission inserts nothing. Q: whether a retry with invalid
    -- content of an already admitted ID is rejected (D4) or answered as accepted (D2).
    (s, if s.admitted.contains "a" && !strict then ["session/attachment-invalid", "accepted"]
        else ["session/attachment-invalid"])
  else if op == "claim" then
    match s.queue with
    | [] => (s, ["empty"])
    | x :: rest => ({ s with queue := rest, claimed := bump s.claimed x }, [x])
  else if op == "removeA" then
    if s.queue.contains "a" then ({ s with queue := removeFirst "a" s.queue }, ["removed"])
    else (s, ["absent"])
  else (s, ["reopened"])

def run (strict : Bool) (i : Input) (s : Expected) : List String → List Checkpoint → Bool
  | [], [] => true
  | op :: ops, c :: cs =>
      let (s', allowed) := next strict i s op
      allowed.contains c.result && c.queue == s'.queue && c.insertions == s'.inserted &&
        c.claims == s'.claimed && run strict i s' ops cs
  | _, _ => false

def Spec (strict : Bool) (i : Input) (o : Answer) : Prop := run strict i {} i.ops o.steps = true

instance (strict : Bool) (i : Input) (o : Answer) : Decidable (Spec strict i o) := by unfold Spec; infer_instance

end Unit13.Rules
