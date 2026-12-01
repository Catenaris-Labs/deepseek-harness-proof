import Lean.Data.Json

/-! Independent judge for T1–T4 of `spec/gate/unit12-tool-removal.md` on the Web
observation of `evidence/gate/unit12-tool-removal/tool-removal.e2e.ts`. It reads the
scenario and the observation and does not use the semantic model.

Fixture facts: under Auto review one turn calls `bash` (call 0), `write` (1), `write`
(2) and `read` (3), each reviewed and allowed in turn; every call but `read` writes its
own marker file. The Bash, Glob and Grep plugins are unloaded after call 0 ran, or while
its review is still pending (`removeDuringReview`). With `stopProjections`, the Host's
shared projection service is disabled while call 2's review is pending; the session then
switches to `danger-full-access` before the service is restored. Stages report the marker
files, whether an old permission context can still read its projections, and the
preset, at each checkpoint. -/

open Lean

namespace Unit12.WebRules

structure Input where
  removeDuringReview : Bool
  stopProjections : Bool
  deriving FromJson

abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def arr (j : Json) : List Json := (j.getArr?.toOption.map Array.toList).getD []
def strs (xs : List String) : Json := Json.arr (xs.map Json.str).toArray
def yes : Json := toJson true
def no : Json := toJson false

def result (n : Nat) (executed : Bool) (code : Option String) : Json := Json.mkObj [
  ("id", Json.str s!"unit12-call-{n}"), ("executed", toJson executed), ("isError", toJson code.isSome),
  ("errorCode", match code with | some c => Json.str c | none => Json.null), ("inactiveProjection", no)]

/-- T1: a revoked binding never runs, even if its review allows it later; T2: the calls
still registered run in the same turn; T3: once the projection service is withdrawn the
pending call does not run and no new call starts. -/
def results (i : Input) (o : Json) : Bool :=
  let first := if i.removeDuringReview then result 0 false (some "UNKNOWN_TOOL") else result 0 true none
  get o "removals" == strs ["bash", "glob", "grep"] &&
    if i.stopProjections then
      get o "results" == Json.arr #[first, result 1 true none, result 2 false (some "ABORTED_BEFORE_DISPATCH")] &&
        get o "callCount" == toJson (3 : Nat) && get o "reviews" == toJson [0, 1, (2 : Nat)]
    else
      get o "results" == Json.arr #[first, result 1 true none, result 2 true none, result 3 true none] &&
        get o "callCount" == toJson (4 : Nat) && get o "reviews" == toJson [0, 1, 2, (3 : Nat)]

/-- T3 T4: the turn settles `aborted / disposed` only when the service is withdrawn; the
stale getter then fails with Cordis's inactive-context error while the live Host and
the tool results do not; the retained projection handle reads the latest preset. -/
def lifecycle (i : Input) (o : Json) : Bool :=
  let stopped := i.stopProjections
  get o "turnEnd" == Json.str (if stopped then "aborted" else "completed") &&
    get o "cancelCause" == (if stopped then Json.str "disposed" else Json.null) &&
    get o "oldGetterInactive" == toJson stopped && get o "hostInactiveProjection" == no &&
    get o "reviewAbort" == (if stopped then Json.str "auto-review integration disposed" else Json.null) &&
    get o "presets" == strs (if stopped then ["workspace-write", "auto", "danger-full-access"] else ["workspace-write", "auto"]) &&
    get o "retainedPreset" == (if stopped then Json.str "danger-full-access" else Json.null) &&
    get o "oldAutoAvailable" == (if stopped then no else Json.null)

/-- The checkpoints: markers appear only for calls that ran; the old reader fails only
while the service is withdrawn. -/
def stages (i : Input) (o : Json) : Bool :=
  let row (files : List Bool) (reader : Bool) (preset : String) :=
    Json.mkObj [("files", toJson files), ("oldReader", toJson reader), ("preset", Json.str preset)]
  let ran := !i.removeDuringReview
  get o "stages" == Json.arr (if i.stopProjections then
      #[row [false, false, false] true "auto", row [ran, false, false] true "auto", row [ran, true, false] true "auto",
        row [ran, true, false] false "danger-full-access", row [ran, true, false] true "danger-full-access"]
    else #[row [false, false, false] true "auto", row [ran, false, false] true "auto", row [ran, true, true] true "auto"])

def Spec (i : Input) (o : Answer) : Prop := (results i o && lifecycle i o && stages i o) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit12.WebRules
