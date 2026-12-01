import Unit12.Model

/-! The semantic model's prediction of the Web tool-removal observation for one scenario:
the checkpoints of `browserStages` and the outcome `judge` accepts, from the same registry
transitions and `finishAllowedReview`. -/

open Lean

namespace Unit12

def resultJson (r : RemovedToolResult) : Json := Json.mkObj [("id", toJson r.id), ("executed", toJson r.executed),
  ("isError", toJson r.isError), ("errorCode", toJson r.errorCode), ("inactiveProjection", toJson r.inactiveProjection)]

def observeRun (i : ToolRemovalInput) : Json :=
  let initial : RegistryState := {}
  let removed := removeTools initial
  let after := if i.stopProjections then withdrawProjections removed else removed
  let first := finishAllowedReview (if i.removeDuringReview then removed else initial) .bash
  let completed := [first, finishAllowedReview removed .write, finishAllowedReview after .write]
  let expected := if mayStart after then completed ++ [finishAllowedReview after .read] else completed
  let stopped := after.turn = .disposed
  Json.mkObj [("stages", toJson (browserStages i)), ("removals", toJson ["bash", "glob", "grep"]),
    ("oldGetterInactive", toJson (!after.projectionsAvailable)), ("hostInactiveProjection", toJson false),
    ("reviewAbort", toJson (if stopped then some "auto-review integration disposed" else none)),
    ("retainedPreset", toJson (if stopped then some "danger-full-access" else none)),
    ("oldAutoAvailable", toJson (if stopped then some false else none)),
    ("presets", toJson (if stopped then ["workspace-write", "auto", "danger-full-access"] else ["workspace-write", "auto"])),
    ("reviews", toJson (List.range expected.length)), ("callCount", toJson expected.length),
    ("turnEnd", toJson (if stopped then "aborted" else "completed")),
    ("cancelCause", toJson (if stopped then some "disposed" else none)),
    ("results", Json.arr (expected.zipIdx.map fun (r, n) => resultJson (observe n r)).toArray)]

end Unit12
