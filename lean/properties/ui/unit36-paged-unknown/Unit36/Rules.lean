import Lean.Data.Json

/-! Independent judge for N1–N4 of `spec/ui/unit36-paged-unknown.md` on the paged Web
step-crash observation of `evidence/ui/unit36-paged-unknown/paged-unknown.e2e.ts`. It reads
the paging shape and the observation and does not use the semantic model.

Fixture facts: step 1 calls `unit36_first_probe` with `ARG_ALPHA` (returns `RESULT_ALPHA`),
step 2 calls `unit32_probe` with `ARG_FRESH`; both use `u33-reused`. The second body
returns before the crash, its result is never recorded. Paging stages: `together` shows the
result page, then the whole history; the split shapes show the result page, the page with
step 2's declaration, the whole history, then the Host's own one-message page and the
whole history again. -/

open Lean

namespace Unit36.Rules

structure Input where
  mode : String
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

def card (name state : String) (args values : List String) : Json :=
  Json.mkObj [("turn", nat 1), ("id", str id), ("name", str name), ("state", str state),
    ("args", strs args), ("values", strs values)]

/-- N2: a result alone has no head. -/
def headless : Json := card "" "error" [] ["unknown"]
/-- N3: step 2's declaration gives its own head; the outcome stays unknown. -/
def second : Json := card "unit32_probe" "error" ["ARG_FRESH"] ["unknown"]
/-- N4: one card per step. -/
def both : Json := Json.arr #[card "unit36_first_probe" "ok" ["ARG_ALPHA"] ["RESULT_ALPHA"], second]

def stages (mode : String) : Json :=
  if mode == "together" then Json.arr #[Json.arr #[headless], both]
  else Json.arr #[Json.arr #[headless], Json.arr #[second], both, Json.arr #[second], both]

def resultOk (r : Json) (step : Nat) (failed : Bool) (value : String) (recorded : Bool) (source : Nat) : Bool :=
  get r "turn" == nat 1 && get r "step" == nat step && get r "recorded" == toJson recorded &&
    get r "sources" == toJson [source] &&
    get r "payload" == Json.mkObj [("id", str id), ("failed", toJson failed), ("values", strs [value])]

/-- N1: unit 33's recovery, with this fixture's first tool. -/
def recovery (o : Json) : Bool :=
  let requests := toJson [([] : List String), [id]]
  get o "crashPreserved" == yes && get o "readLeftDisk" == yes && get o "prefixKept" == yes &&
    get o "passiveComplete" == yes && get o "newProcess" == yes &&
    (match arr (get o "before") with | [r] => resultOk r 1 false "RESULT_ALPHA" true 0 | _ => false) &&
    (match arr (get o "cold") with
      | [a, b] => resultOk a 1 false "RESULT_ALPHA" true 0 && resultOk b 2 true "unknown" false 1
      | _ => false) &&
    (match arr (get o "repair") with
      | [r, s, t] => get r "sources" == toJson [(1 : Nat)] && get r "step" == nat 2 &&
          get r "code" == str "TOOL_OUTCOME_UNKNOWN" && get r "id" == str id &&
          get s "type" == str "step/end" && get t "reason" == str "interrupted"
      | _ => false) &&
    (match arr (get o "calls") with
      | [a, b] => get a "name" == str "unit36_first_probe" && get a "step" == nat 1 && get a "arg" == str "ARG_ALPHA" &&
          get b "name" == str "unit32_probe" && get b "step" == nat 2 && get b "arg" == str "ARG_FRESH"
      | _ => false) &&
    get o "errorCodes" == strs ["", "TOOL_OUTCOME_UNKNOWN"] && get o "terminal" == strs ["interrupted"] &&
    get o "barrierEffects" == effects && get o "finalEffects" == effects && get o "requests" == requests &&
    (arr (get o "frames")).all (fun f => get f "effects" == strs ["ARG_ALPHA", "ARG_FRESH"] && get f "requests" == requests) &&
    get o "adopt" == Json.mkObj [("accepted", Json.mkObj [("accepted", yes)]), ("prefixKept", yes),
      ("appended", strs ["session/end-seed"]), ("running", no)] &&
    get o "reopened" == Json.mkObj [("newProcess", yes), ("served", yes), ("disk", yes), ("active", no)] &&
    get o "providerErrors" == Json.arr #[]

def Spec (i : Input) (o : Answer) : Prop :=
  (recovery o && get o "stages" == stages i.mode && get o "cards" == both && get o "refreshed" == both) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit36.Rules
