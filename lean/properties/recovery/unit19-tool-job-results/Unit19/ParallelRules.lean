import Lean.Data.Json

/-! Independent judge for P1 and P2 of `spec/recovery/unit19-tool-job-results.md` on the
Web parallel-read observation of `evidence/recovery/unit19-tool-job-results/tool-job-results.e2e.ts`.
It reads the mode and the observation and does not use the semantic model.

Fixture facts: one model response asks for three reads of slots `a`, `b`, `c` — as three
Native calls, or as three parallel `tools.read` sub-calls of one `run_code` program. `a`
and `c` exist (`READ_A`, `READ_C`); `b` is missing and fails (`MISSING_B`). All three
bodies are held after they start and released `c`, `b`, `a`. The observation reports the
starts and completions, the results committed after the first two releases, the
committed results with the call each belongs to, what the caller received, and the
durable call identities (Native call slots, or PTC sub-call ordinals and whether each
names the `run_code` call as parent). -/

open Lean

namespace Unit19.ParallelRules

structure Input where
  mode : String
  deriving FromJson

abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def strs (xs : List String) : Json := Json.arr (xs.map Json.str).toArray

def result (slot value : String) (failed : Bool) : Json :=
  Json.mkObj [("id", Json.str slot), ("payload", Json.mkObj [("value", Json.str value), ("failed", toJson failed)])]

/-- Each result keeps its own call: `a` and `c` succeed with their file, `b` fails. -/
def owned : Json := Json.arr #[result "a" "READ_A" false, result "b" "MISSING_B" true, result "c" "READ_C" false]

/-- P1 P2: the three bodies overlap, a later one finishes first, and nothing is
committed while the first in order is outstanding; then all commit in order. -/
def order (o : Json) : Bool :=
  get o "starts" == strs ["a", "b", "c"] && get o "physicalCompletion" == strs ["c", "b", "a"] &&
    get o "committedAfter" == toJson [0, (0 : Nat)] && get o "beforeHead" == strs [] &&
    get o "commits" == owned && get o "received" == owned

/-- P1: Native results carry the calls' own IDs. P2: each sub-call has its own ordinal
sub-call ID and names the `run_code` call. -/
def identity (i : Input) (o : Json) : Bool :=
  if i.mode == "ptc" then get o "ids" == strs ["1", "2", "3"] && get o "parents" == toJson [true, true, true]
  else get o "ids" == strs ["a", "b", "c"] && get o "parents" == Json.arr #[]

def Spec (i : Input) (o : Answer) : Prop := (order o && identity i o) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit19.ParallelRules
