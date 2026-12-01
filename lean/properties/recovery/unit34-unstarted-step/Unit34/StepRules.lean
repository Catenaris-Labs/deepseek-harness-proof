import Lean.Data.Json

/-! Independent judge for F2–F4 of `spec/recovery/unit34-unstarted-step.md` on the Web
step-crash observation of `evidence/shared/step-crash.ts` (`observeStepCrash`) at the
`declared-before-start` cut. It reads the cut and the observation and does not use the
semantic model.

Fixture facts: both steps call `unit32_probe` with `u34-reused`; the first argument
`ARG_ALPHA` returns `RESULT_ALPHA`; the Host is killed after the second step's
declaration (`ARG_FRESH`) and before its `tool/call`. Hosts are reported as `first`,
`second`, `third`; a result's source is the index of the recorded call it answers. -/

open Lean

namespace Unit34.StepRules

structure Input where
  boundary : String
  deriving FromJson

abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def arr (j : Json) : List Json := (j.getArr?.toOption.map Array.toList).getD []
def str (s : String) : Json := Json.str s
def strs (xs : List String) : Json := Json.arr (xs.map Json.str).toArray
def nat (n : Nat) : Json := toJson n
def yes : Json := toJson true
def no : Json := toJson false

def id := "u34-reused"

def call (step : Nat) (arg : String) : Json := Json.mkObj [("turn", nat 1), ("step", nat step), ("id", str id),
  ("name", str "unit32_probe"), ("arg", str arg)]

/-- F2: the declared but unstarted call is closed with `TOOL_NOT_STARTED`, citing no
start, in its own turn and step; the first result stays; the step and turn close. -/
def f2 (o : Json) : Bool :=
  get o "declarations" == Json.arr #[call 1 "ARG_ALPHA", call 2 "ARG_FRESH"] &&
    get o "calls" == Json.arr #[call 1 "ARG_ALPHA"] &&
    (match arr (get o "repair") with
     | [r, s, t] => get r "type" == str "tool/result" && get r "sources" == Json.arr #[] &&
         get r "turn" == nat 1 && get r "step" == nat 2 && get r "code" == str "TOOL_NOT_STARTED" &&
         get r "id" == str id && get s "type" == str "step/end" &&
         get t "type" == str "turn/end" && get t "reason" == str "interrupted"
     | _ => false) &&
    (match arr (get o "cold") with
     | [a, b] => get a "step" == nat 1 && get a "recorded" == yes && get a "sources" == toJson [(0 : Nat)] &&
         get (get a "payload") "failed" == no &&
         get b "step" == nat 2 && get b "recorded" == no && get b "sources" == Json.arr #[] &&
         get (get b "payload") "failed" == yes && get (get b "payload") "id" == str id
     | _ => false) &&
    get o "errorCodes" == strs ["", "TOOL_NOT_STARTED"] && get o "terminal" == strs ["interrupted"] &&
    get o "prefixKept" == yes && get o "crashPreserved" == yes && get o "readLeftDisk" == yes

/-- F3: one card per step, each with its own declaration's name and argument. -/
def f3 (o : Json) : Bool :=
  let cardOk (c : Json) (state arg : String) := get c "turn" == nat 1 && get c "id" == str id &&
    get c "name" == str "unit32_probe" && get c "state" == str state && get c "args" == strs [arg]
  let ok (cs : Json) := match arr cs with
    | [a, b] => cardOk a "ok" "ARG_ALPHA" && get a "values" == strs ["RESULT_ALPHA"] && cardOk b "error" "ARG_FRESH"
    | _ => false
  ok (get o "cards") && get o "refreshed" == get o "cards"

/-- F4: the second body never runs, before or after recovery; nothing asks the model again. -/
def f4 (o : Json) : Bool :=
  let effects := Json.arr #[Json.arr #[str "first", str id, str "ARG_ALPHA"]]
  get o "barrierEffects" == effects && get o "finalEffects" == effects &&
    get o "requests" == toJson [([] : List String), [id]] && get o "providerErrors" == Json.arr #[] &&
    (arr (get o "frames")).all (fun f => get f "effects" == strs ["ARG_ALPHA"]) &&
    get (get o "adopt") "running" == no && get (get o "reopened") "active" == no

def Spec (_ : Input) (o : Answer) : Prop := (f2 o && f3 o && f4 o) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit34.StepRules
