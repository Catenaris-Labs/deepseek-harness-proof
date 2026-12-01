import Lean.Data.Json

/-! Independent judge for S1–S4 of `spec/isolation/unit7-session-isolation.md`.
It reads the raw input and the observed answer and does not use the semantic
model. The roots, sessions and grant schedule are the probe's fixture. -/

open Lean

namespace Unit7.Rules

structure Input where
  owner : String
  plan : String
  revocation : String
  seeded : Bool
  deriving FromJson

structure Policy where
  sessionId : String
  workspace : String
  extra : List String
  mode : String
  deriving FromJson

structure Write where
  root : String
  code : String
  contents : String
  deriving FromJson

structure Observation where
  policy : Policy
  writes : List Write
  deriving FromJson

structure Answer where
  steps : List (List Observation)
  retained : List Observation
  deriving FromJson

def roots : List String := ["workspaceA", "workspaceB", "fallback", "shared", "extra"]

def peer (o : String) : String := if o == "a" then "b" else "a"

/-- Active registrations of the extra root after each step, as (session, handle).
Step 0 precedes the primary grant; the plan's changes follow it. -/
def grants (i : Input) : List (List (String × String)) :=
  let primary := [(i.owner, "primary")]
  match i.plan with
  | "single" => [[], primary, []]
  | "duplicate" => [[], primary, primary ++ [(i.owner, "duplicate")], [(i.owner, "duplicate")], []]
  | _ => [[], primary, primary ++ [(peer i.owner, "peer")], [(peer i.owner, "peer")], []]

def workspaceOf (s : String) : String := if s == "a" then "workspaceA" else "workspaceB"

/-- S4: allowed roots write the marker; any other root is denied and left as it was. -/
def writesOk (i : Input) (allowed : List String) (ws : List Write) : Bool :=
  ws.map (·.root) == roots && ws.all fun w =>
    if allowed.contains w.root then w.code == "ok" && w.contents == "written"
    else w.code == "FS_SANDBOX_DENIED" && w.contents == (if i.seeded then "original" else "missing")

/-- S1 S3: a policy names its session, its workspace, the shared root and the extra root
exactly when that session holds an active grant. -/
def observationOk (i : Input) (session workspace : String) (extra : Bool) (o : Observation) : Bool :=
  let allowed := [workspace, "shared"] ++ (if extra then ["extra"] else [])
  o.policy.sessionId == session && o.policy.workspace == workspace &&
    o.policy.mode == "workspace-write" &&
    o.policy.extra == ["shared"] ++ (if extra then ["extra"] else []) &&
    writesOk i allowed o.writes

/-- S1: sessions a and b see their own grants. A session rebuilt from the owner's id and
log inherits none. A call without a session uses the deployment's workspace. -/
def stepOk (i : Input) (active : List (String × String)) (obs : List Observation) : Bool :=
  let holds s := active.any (·.1 == s)
  match obs with
  | [a, b, restored, agentless] =>
      observationOk i "a" "workspaceA" (holds "a") a &&
      observationOk i "b" "workspaceB" (holds "b") b &&
      observationOk i i.owner (workspaceOf i.owner) false restored &&
      observationOk i "agentless" "fallback" false agentless
  | _ => false

/-- S3: a resolved policy keeps the set it had. The policy taken before the grant never
allows the extra root; the one taken while granted still allows it after revocation. -/
def retainedOk (i : Input) (rs : List Observation) : Bool :=
  let ws := workspaceOf i.owner
  match rs with
  | [beforeWhileGranted, beforeAtEnd, grantedAtEnd] =>
      observationOk i i.owner ws false beforeWhileGranted &&
      observationOk i i.owner ws false beforeAtEnd &&
      observationOk i i.owner ws true grantedAtEnd
  | _ => false

def Spec (i : Input) (o : Answer) : Prop :=
  (o.steps.length == (grants i).length &&
    (List.zip (grants i) o.steps).all (fun (g, s) => stepOk i g s) &&
    retainedOk i o.retained) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit7.Rules
