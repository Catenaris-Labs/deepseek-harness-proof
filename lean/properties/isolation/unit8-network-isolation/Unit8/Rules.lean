import Lean.Data.Json

/-! Independent judge for N1–N4 of `spec/isolation/unit8-network-isolation.md`.
It reads the raw input and the observed answer and does not use the semantic
model. The two services and their order are the probe's fixture. -/

open Lean

namespace Unit8.Rules

structure Input where
  allow : String
  family : String
  entry : String
  request : String
  deriving FromJson

structure Attempt where
  code : String
  spawns : List String
  connections : Nat
  requests : Nat
  deriving FromJson

structure Answer where
  first : Attempt
  second : Attempt
  deriving FromJson

def allowed (i : Input) (target : String) : Bool :=
  i.allow == "both" || i.allow == target

/-- No connection and no request reached the service. -/
def untouched (a : Attempt) : Bool := a.connections == 0 && a.requests == 0

/-- N1 N2 N3 N4 for one connection attempt to one service. -/
def attemptOk (i : Input) (target : String) (a : Attempt) : Bool :=
  -- N3: an explicit override or a full-access policy is refused before any process starts.
  if i.request == "override" || i.request == "fullAccess" then
    a.code == "guardDenied" && a.spawns.isEmpty && untouched a
  -- N2: without a usable Seatbelt runner the deployment refuses to run the command.
  -- No unsandboxed process may start in its place.
  else if i.request == "runnerUnavailable" then
    a.code == "unavailable" && a.spawns.all (· == "seatbelt") && untouched a
  -- N2 N3: exactly one Seatbelt-wrapped process, with no retry under other permissions.
  -- N1 N4: an allowed port answers through one connection; any other port sees none.
  else
    a.spawns == ["seatbelt"] &&
      if allowed i target then a.code == "reachable" && a.connections == 1 && a.requests == 1
      else a.code == "blocked" && untouched a

def Spec (i : Input) (o : Answer) : Prop :=
  (attemptOk i "first" o.first && attemptOk i "second" o.second) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit8.Rules
