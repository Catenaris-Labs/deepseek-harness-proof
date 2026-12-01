import Lean.Data.Json

/-! Independent judge for K1–K4 of `spec/recovery/unit32-call-restart.md` on the Web
restart observation of `evidence/recovery/unit32-call-restart/call-restart.e2e.ts`. It
reads the scenario and the observation and does not use the semantic model.

Fixture facts: every call uses the ID `u32-reused` and the tool `unit32_probe`; argument
`ARG_X` returns `RESULT_X`, and `ARG_BETA` fails. The rejected scenario declares the ID
twice in one batch; the split scenario uses it in two steps of one Turn. Host processes
are reported as `first` and `second`. -/

open Lean

namespace Unit32.Rules

structure Input where
  scenario : String
  deriving FromJson

abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def arr (j : Json) : List Json := (j.getArr?.toOption.map Array.toList).getD []
def str (s : String) : Json := Json.str s
def strs (xs : List String) : Json := Json.arr (xs.map Json.str).toArray
def nat (n : Nat) : Json := toJson n
def yes : Json := toJson true

def id := "u32-reused"

def card (turn : Nat) (state arg result : String) : Json :=
  Json.mkObj [("turn", nat turn), ("id", str id), ("name", str "unit32_probe"), ("state", str state),
    ("args", strs [arg]), ("values", strs [result])]

def effect (host arg : String) : Json := Json.arr #[str host, str id, str arg]

/-- K3: one card per step's call, from the call's argument and its own result. -/
def splitCards : Json := Json.arr #[card 1 "ok" "ARG_ALPHA" "RESULT_ALPHA", card 1 "error" "ARG_BETA" "RESULT_BETA"]

/-- K4: the rejected batch ends the Turn before any call. -/
def rejectedTurn (t : Json) : Bool :=
  get t "number" == nat 1 && get t "terminal" == str "INVALID_RESPONSE" &&
    get t "attempts" == Json.arr #[strs [id, id]] && arr (get t "calls") == [] && arr (get t "results") == []

/-- K3: two calls in increasing steps, each answered by a result in its own step. -/
def splitTurn (t : Json) : Bool :=
  get t "number" == nat 1 && get t "terminal" == str "completed" &&
    match arr (get t "calls"), arr (get t "results") with
    | [a, b], [ra, rb] =>
        get a "id" == str id && get b "id" == str id && get a "arg" == str "ARG_ALPHA" && get b "arg" == str "ARG_BETA" &&
        get a "step" == nat 1 && get b "step" == nat 2 && get ra "step" == nat 1 && get rb "step" == nat 2 &&
        get (get ra "payload") "failed" == toJson false && get (get rb "payload") "failed" == yes &&
        get (get ra "payload") "values" == strs ["RESULT_ALPHA"] && get (get rb "payload") "values" == strs ["RESULT_BETA"]
    | _, _ => false

def k1 (o : Json) : Bool :=
  get o "coldReadError" == Json.null && get o "servedBeforeCrash" == yes && get o "crashPreserved" == yes && get o "coldEqualsDisk" == yes &&
    get o "newProcess" == yes && get o "before" == get o "cold"

def k2 (o : Json) : Bool :=
  get o "effectsAfterReopen" == get o "effectsBeforeCrash" && get o "requestsAfterReopen" == nat 0 &&
    (match arr (get o "frames") with
      | f :: rest => (rest.take 4).all (· == f) && rest.length ≥ 4
      | [] => false)

def k3 (rejected : Bool) (o : Json) : Bool :=
  let expected := if rejected then Json.arr #[] else splitCards
  get o "warmCards" == expected && get o "coldCards" == expected && get o "refreshed" == expected

def k4 (rejected : Bool) (o : Json) : Bool :=
  let requests := arr (get o "requests")
  get o "finalServed" == yes && get o "prefixKept" == yes && get o "providerErrors" == Json.arr #[] &&
    requests.all (fun r => get r "foreignResults" == nat 0) &&
  if rejected then
    let f := get o "followup"
    (match arr (get o "before") with | [t] => rejectedTurn t | _ => false) &&
    get o "effectsBeforeCrash" == Json.arr #[] && requests.length == 1 &&
    get f "sameSession" == yes && get f "newRequestId" == yes && get f "accepted" == yes &&
    get f "effects" == Json.arr #[effect "second" "ARG_FRESH"] &&
    (let rs := arr (get f "requests")
     rs.length == 2 && rs.all (fun r => get r "prompt" == str "U32 continue after restart" &&
       get r "earlierPrompts" == nat 1 && get r "earlierTools" == nat 0 && get r "foreignResults" == nat 0) &&
     (rs.getLast?.map (get · "results")) == some (strs ["RESULT_FRESH"])) &&
    (match arr (get o "after") with
      | [prior, fresh] => prior == (arr (get o "before")).headD Json.null && get fresh "number" == nat 2 &&
          get fresh "terminal" == str "completed" &&
          (match arr (get fresh "calls") with | [c] => get c "id" == str id && get c "arg" == str "ARG_FRESH" | _ => false)
      | _ => false) &&
    get o "finalCards" == Json.arr #[card 2 "ok" "ARG_FRESH" "RESULT_FRESH"] &&
    get o "requestIds" == toJson [0, 1]
  else
    (match arr (get o "before") with | [t] => splitTurn t | _ => false) &&
    get o "effectsBeforeCrash" == Json.arr #[effect "first" "ARG_ALPHA", effect "first" "ARG_BETA"] &&
    requests.map (get · "results") == [strs [], strs ["RESULT_ALPHA"], strs ["RESULT_ALPHA", "RESULT_BETA"]] &&
    get o "after" == get o "cold" && get o "followup" == Json.null && get o "finalCards" == splitCards &&
    get o "requestIds" == toJson [(0 : Nat)]

def Spec (i : Input) (o : Answer) : Prop :=
  let rejected := i.scenario == "rejected"
  (k1 o && k2 o && k3 rejected o && k4 rejected o) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit32.Rules
