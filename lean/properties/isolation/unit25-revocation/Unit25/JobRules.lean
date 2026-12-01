import Lean.Data.Json

/-! Independent judge for V2 and V3 of `spec/isolation/unit25-revocation.md` on the Web
job observation of `evidence/isolation/unit25-revocation/revocation.e2e.ts`. It reads the
observation and does not use the semantic model.

Fixture facts: the owner's Bash job prints `U25_RUN`, waits for a gate, prints `U25_END`,
appends `once` to an effect file and exits 0. A viewer follows the job, then is revoked;
the gate opens afterwards. Stages report the job's status, its output markers, whether
the viewer can observe it and whether the stage names the started job: before the revoke,
right after it, and after the job completes. -/

open Lean

namespace Unit25.JobRules

structure Input where
  case : String
  deriving FromJson

abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def strs (xs : List String) : Json := Json.arr (xs.map Json.str).toArray
def yes : Json := toJson true
def no : Json := toJson false

def stage (status : String) (output : List String) (viewer : Bool) : Json :=
  Json.mkObj [("status", Json.str status), ("output", strs output), ("viewer", toJson viewer), ("sameJob", yes)]

/-- V2: the viewer saw the running job before the revoke and loses both its old stream
and new ones at once. V3: the revoke neither stops nor restarts the owner's job: it keeps
running under the same ID, completes once with exit 0, its output and effect appearing
once. -/
def Spec (_ : Input) (o : Answer) : Prop :=
  (get o "stages" == Json.arr #[stage "running" ["U25_RUN"] true, stage "running" ["U25_RUN"] false,
      stage "completed" ["U25_RUN", "U25_END"] false] &&
    get o "viewerBefore" == strs ["U25_RUN"] && get o "oldStreamDenied" == yes && get o "newStreamDenied" == yes &&
    get o "ownerFinalStatus" == Json.str "completed" && get o "ownerOutput" == strs ["U25_RUN", "U25_END"] &&
    get o "sameFinalJob" == yes && get o "exitCode" == toJson (0 : Nat) && get o "effects" == toJson (1 : Nat)) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit25.JobRules
