import Lean.Data.Json

/-! Independent judge for U1–U5 of `spec/recovery/unit33-interrupted-step.md` on the Web
step-crash observation of `evidence/shared/step-crash.ts` (`observeStepCrash`). It reads
the crash boundary and the observation and does not use the semantic model.

Fixture facts: both steps call `unit32_probe` with `u33-reused`; the first argument
`ARG_ALPHA` returns `RESULT_ALPHA`, the second `ARG_FRESH` returns before the crash but
its result is never recorded. Hosts are reported as `first`, `second`, `third`; a
result's source is the index of the recorded call it answers. -/

open Lean

namespace Unit33.Rules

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

def id := "u33-reused"
def effect (arg : String) : Json := Json.arr #[str "first", str id, str arg]
def effects : Json := Json.arr #[effect "ARG_ALPHA", effect "ARG_FRESH"]

def resultOk (r : Json) (step : Nat) (failed : Bool) (value : String) (recorded : Bool) (source : Nat) : Bool :=
  get r "turn" == nat 1 && get r "step" == nat step && get r "recorded" == toJson recorded &&
    get r "sources" == toJson [source] &&
    get r "payload" == Json.mkObj [("id", str id), ("failed", toJson failed), ("values", strs [value])]

/-- U1: the first step's recorded result keeps its source and value; reading leaves the disk. -/
def u1 (o : Json) : Bool :=
  get o "crashPreserved" == yes && get o "readLeftDisk" == yes && get o "prefixKept" == yes &&
    get o "passiveComplete" == yes && get o "newProcess" == yes &&
    (match arr (get o "before") with | [r] => resultOk r 1 false "RESULT_ALPHA" true 0 | _ => false) &&
    (match arr (get o "cold") with | r :: _ => resultOk r 1 false "RESULT_ALPHA" true 0 | _ => false)

/-- U2: the missing result is appended as unknown for the second call, then the step and Turn close. -/
def u2 (o : Json) : Bool :=
  (match arr (get o "repair") with
    | [r, s, t] => get r "type" == str "tool/result" && get r "sources" == toJson [(1 : Nat)] &&
        get r "turn" == nat 1 && get r "step" == nat 2 && get r "code" == str "TOOL_OUTCOME_UNKNOWN" &&
        get r "id" == str id && get s "type" == str "step/end" &&
        get t "type" == str "turn/end" && get t "reason" == str "interrupted"
    | _ => false) &&
  (match arr (get o "cold") with | [_, r] => resultOk r 2 true "unknown" false 1 | _ => false) &&
  get o "errorCodes" == strs ["", "TOOL_OUTCOME_UNKNOWN"] && get o "terminal" == strs ["interrupted"] &&
  (match arr (get o "calls") with
    | [a, b] => get a "step" == nat 1 && get b "step" == nat 2 && get a "id" == str id && get b "id" == str id &&
        get a "arg" == str "ARG_ALPHA" && get b "arg" == str "ARG_FRESH"
    | _ => false)

/-- U3: each body ran once, in the first Host; the model was asked twice, before the crash. -/
def u3 (o : Json) : Bool :=
  let requests := toJson [([] : List String), [id]]
  get o "barrierEffects" == effects && get o "finalEffects" == effects && get o "requests" == requests &&
    get o "providerErrors" == Json.arr #[] &&
    (arr (get o "frames")).all (fun f => get f "effects" == strs ["ARG_ALPHA", "ARG_FRESH"] && get f "requests" == requests)

def card (state arg value : String) : Json :=
  Json.mkObj [("turn", nat 1), ("id", str id), ("name", str "unit32_probe"), ("state", str state),
    ("args", strs [arg]), ("values", strs [value])]

/-- U4: one card per step, the second stating that its outcome is unknown. -/
def u4 (o : Json) : Bool :=
  let expected := Json.arr #[card "ok" "ARG_ALPHA" "RESULT_ALPHA", card "error" "ARG_FRESH" "unknown"]
  get o "cards" == expected && get o "refreshed" == expected

/-- U5: adoption only appends the seed marker; the third Host reads the same repaired log. -/
def u5 (o : Json) : Bool :=
  get o "accepted" == Json.mkObj [("accepted", yes)] &&
    get o "adopt" == Json.mkObj [("accepted", Json.mkObj [("accepted", yes)]), ("prefixKept", yes),
      ("appended", strs ["session/end-seed"]), ("running", no)] &&
    get o "reopened" == Json.mkObj [("newProcess", yes), ("served", yes), ("disk", yes), ("active", no)]

def Spec (_ : Input) (o : Answer) : Prop := (u1 o && u2 o && u3 o && u4 o && u5 o) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit33.Rules
