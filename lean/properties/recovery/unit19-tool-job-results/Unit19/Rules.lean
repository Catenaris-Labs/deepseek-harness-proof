import Lean.Data.Json

/-! Independent judge for J1 and J2 of `spec/recovery/unit19-tool-job-results.md` on
the job-registry component trace, with `docs/subsystems/jobs.md`. It reads the
operations and observed rows and does not use the semantic model. Two jobs `A`
and `B` start running. -/

open Lean

namespace Unit19.Rules

structure Op where
  action : String
  label : String
  text : String
  deriving FromJson

structure Input where
  ops : List Op
  deriving FromJson

structure Row where
  reply : List String
  a : String × List String
  b : String × List String
  deriving FromJson

structure Answer where
  value : List Row
  deriving FromJson

structure Job where
  status : String := "running"
  output : List String := []
  cursor : Nat := 0

structure Expected where
  a : Job := {}
  b : Job := {}

def Expected.get (s : Expected) (l : String) : Job := if l == "A" then s.a else s.b
def Expected.put (s : Expected) (l : String) (j : Job) : Expected := if l == "A" then { s with a := j } else { s with b := j }

/-- The next state and the reply the rules require. -/
def next (s : Expected) (op : Op) : Expected × List String :=
  let j := s.get op.label
  match op.action with
  | "appendLine" =>
      -- Settlement ends the stream: output after a terminal status is not retained.
      -- `JobHandle.append` drops an empty chunk.
      (if j.status == "running" && !op.text.isEmpty then s.put op.label { j with output := j.output ++ [op.text] }
       else s, [])
  | "read" =>
      -- J2: the model reads what it has not consumed, through its own cursor.
      (s.put op.label { j with cursor := j.output.length }, j.output.drop j.cursor)
  | "view" =>
      -- J2: an observer reads all retained output without moving the model's cursor.
      (s, j.output)
  | terminal =>
      -- J1: the first terminal outcome stands.
      let status := if terminal == "finish" then "completed" else if terminal == "fail" then "failed" else "killed"
      (if j.status == "running" then s.put op.label { j with status := status } else s, [])

def run (s : Expected) : List Op → List Row → Bool
  | [], [] => true
  | op :: ops, r :: rs =>
      let (s', reply) := next s op
      r.reply == reply && r.a == (s'.a.status, s'.a.output) && r.b == (s'.b.status, s'.b.output) && run s' ops rs
  | _, _ => false

def Spec (i : Input) (o : Answer) : Prop := run {} i.ops o.value = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit19.Rules
