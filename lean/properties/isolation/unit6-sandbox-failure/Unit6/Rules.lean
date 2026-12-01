import Lean.Data.Json

/-! Independent judge for S1–S3 of `spec/isolation/unit6-sandbox-failure.md`.
It reads the raw input and the observed answer and does not use the semantic
model. -/

open Lean

namespace Unit6.Rules

structure Input where
  mode : String
  fault : String
  entry : String
  deriving FromJson

structure Answer where
  spawns : List String
  commandRan : Bool
  isError : Bool
  code : Option String
  kind : Option String
  jobStatus : Option String
  jobDetail : Option String
  deriving FromJson

def restricted (i : Input) : Bool := i.mode == "readOnly" || i.mode == "workspaceWrite"

def terminal (status : Option String) : Bool :=
  match status with
  | some s => s != "running" && s != "stopping"
  | none => false

/-- S1: a restricted mode never starts the original command, wrapped or not. -/
def neverRuns (o : Answer) : Bool :=
  !o.commandRan && !o.spawns.contains "raw" && !o.spawns.contains "unexpected"

/-- S2: a foreground failure carries `SANDBOX_UNAVAILABLE`. A background call may first
return its job; a preparation failure then shows in the job's terminal status, and a runner
start or initialisation failure in its terminal detail. -/
def reported (i : Input) (o : Answer) : Bool :=
  if i.entry == "background" then
    !o.isError && o.kind == some "background" && terminal o.jobStatus &&
      (if i.fault == "prepareUnavailable" then o.jobStatus == some "failed"
       else decide (((o.jobDetail.getD "").toLower.splitOn "sandbox").length > 1))
  else o.isError && o.code == some "SANDBOX_UNAVAILABLE"

/-- S3: under explicit full access the same command runs directly and succeeds. -/
def positiveControl (i : Input) (o : Answer) : Bool :=
  o.commandRan && !o.isError && o.spawns == ["raw"] &&
    (i.entry != "background" || o.jobStatus == some "completed")

def Spec (i : Input) (o : Answer) : Prop :=
  (if restricted i then neverRuns o && reported i o else positiveControl i o) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit6.Rules
