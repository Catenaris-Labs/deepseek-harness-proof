import Lean.Data.Json

/-! Independent judge for A1–A3 of `spec/approval/unit5-approval-binding.md`.
It reads the raw input and the observed answer. It does not import or call the
semantic model. The fixture identities below are the probe's setup. -/

open Lean

namespace Unit5.Rules

structure Input where
  placement : String
  first : String
  planA : String
  planB : String
  schedule : String
  deriving FromJson

structure Key where
  sessionId : String
  callId : String
  deriving FromJson, BEq

structure Call where
  outcomes : List String
  result : String
  deriving FromJson

structure Execution where
  sessionId : String
  callId : String
  marker : String
  deriving FromJson

structure Step where
  a : Call
  b : Call
  executions : List Execution
  deriving FromJson

structure Answer where
  requests : List Key
  asks : List Key
  steps : List Step
  deriving FromJson

/-- The probe's two calls. Slot b differs from a by session, by call ID, or by both. -/
def fixture (placement slot : String) : Key :=
  if slot == "a" then ⟨"session-a", "call-a"⟩
  else if placement == "sameSession" then ⟨"session-a", "call-b"⟩
  else if placement == "differentSessions" then ⟨"session-b", "call-b"⟩
  else ⟨"session-b", "call-a"⟩

/-- The controlled action a plan performs first or second. -/
def action (plan : String) (second : Bool) : String :=
  if second then (if plan.startsWith "cancel" then (if plan.endsWith "Approve" then "approve" else "deny") else "cancel")
  else (if plan.startsWith "approve" then "approve" else if plan.startsWith "deny" then "deny" else "cancel")

/-- The schedule string names the slot of each of the four actions in order. -/
def actions (i : Input) : List (String × String) :=
  let (_, _, out) := i.schedule.toList.foldl (fun (seenA, seenB, acc) c =>
    if c == 'a' then (true, seenB, acc ++ [("a", action i.planA seenA)])
    else (seenA, true, acc ++ [("b", action i.planB seenB)])) (false, false, [])
  out

/-- A2: the first action on a call decides it. Later replies or cancellation change nothing. -/
def decided (i : Input) (k : Nat) (slot : String) : Option String :=
  ((actions i).take k |>.find? (·.1 == slot)).map (·.2)

/-- A1 A2 A3 for one call after `k` actions. Error codes are not documented here,
so a refused call is only required not to succeed and not to stay pending. -/
def callOk (d : Option String) (c : Call) : Bool :=
  match d with
  | none => c.outcomes.isEmpty && c.result == "pending"
  | some "approve" => c.outcomes == ["allowed-once"] && c.result == "ok"
  | some "deny" => c.outcomes == ["rejected"] && c.result != "ok" && c.result != "pending"
  | some _ => c.outcomes == ["cancelled"] && c.result != "ok" && c.result != "pending"

/-- A1: exactly the approved calls have run, each once, as themselves. -/
def executionsOk (i : Input) (k : Nat) (es : List Execution) : Bool :=
  let ran := ["a", "b"].filter fun s => decided i k s == some "approve"
  es.length == ran.length && ran.all fun s =>
    let key := fixture i.placement s
    (es.filter fun e => e.marker == s && e.sessionId == key.sessionId && e.callId == key.callId).length == 1

def Spec (i : Input) (o : Answer) : Prop :=
  let keys := [fixture i.placement "a", fixture i.placement "b"]
  let same (xs : List Key) := xs.length == 2 && keys.all (fun k => xs.contains k)
  -- A3: each call asks once in its own session; the two requests stay distinct.
  (same o.requests && same o.asks && o.steps.length == 5 &&
    (List.range 5).all fun k => match o.steps[k]? with
      | none => false
      | some s => callOk (decided i k "a") s.a && callOk (decided i k "b") s.b &&
                  executionsOk i k s.executions) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit5.Rules
