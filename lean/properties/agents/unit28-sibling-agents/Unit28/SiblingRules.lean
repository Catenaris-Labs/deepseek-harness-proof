import Lean.Data.Json

/-! Independent judge for C1–C3 of `spec/agents/unit28-sibling-agents.md` on the Web
sibling observation of `evidence/agents/unit28-sibling-agents/sibling-agents.e2e.ts`. It
reads the provider, the case and the observation and does not use the semantic model.

Fixture facts: the parent delegates two children, `ALPHA` and `BRAVO`, with the `spawn`
or `fork` provider. Each child calls the probe tool once with the same call ID
`unit28-same`; the bodies wait until both are in flight. In `bothSuccess`, BRAVO is
released first and both return `VALUE_<label>_OK`; in `mixed`, ALPHA is released first
and BRAVO fails with `VALUE_BRAVO_ERROR`. Each child reports whether the guard, body,
audit and model saw its own session, whether it names the parent, the call IDs the guard,
body, audit call, audit result and model result saw, and the values and failure flags
the body, audit and model saw. Stages report, before and after each release and at the
end, each child's own logged calls, results and values, and the parent's settlement
notices by sender label. -/

open Lean

namespace Unit28.SiblingRules

structure Input where
  provider : String
  scenario : String
  deriving FromJson

abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def arr (j : Json) : List Json := (j.getArr?.toOption.map Array.toList).getD []
def strs (xs : List String) : Json := Json.arr (xs.map Json.str).toArray
def yes : Json := toJson true

def failedB (i : Input) : Bool := i.scenario == "mixed"
def value (i : Input) (label : String) : String :=
  "VALUE_" ++ label ++ (if label == "BRAVO" && failedB i then "_ERROR" else "_OK")
def order (i : Input) : List String := if failedB i then ["ALPHA", "BRAVO"] else ["BRAVO", "ALPHA"]

def notice (i : Input) (label : String) : Json :=
  Json.mkObj [("sender", Json.str label), ("value", Json.str (value i label))]

/-- C1: each child's guard, body, audit and model result belong to that child under the
shared call ID, with that child's own value and failure. -/
def c1 (i : Input) (o : Json) : Bool :=
  let child (label : String) (c : Json) :=
    let failed := label == "BRAVO" && failedB i
    get c "ownSession" == yes && get c "parentLinked" == yes &&
      get c "callIds" == strs (List.replicate 5 "unit28-same") &&
      get c "values" == strs (List.replicate 3 (value i label)) &&
      get c "failed" == toJson (List.replicate 3 failed)
  (match arr (get o "children") with
   | [a, b] => child "ALPHA" a && child "BRAVO" b
   | _ => false) &&
    get o "distinctChildren" == yes && get o "tokens" == toJson (2 : Nat) &&
    -- A lane logs only its own call, and at most its own result.
    (arr (get o "stages")).all fun s => match arr (get s "lanes") with
      | [a, b] => [("ALPHA", a), ("BRAVO", b)].all fun (label, lane) =>
          get lane "starts" == strs ["unit28-same"] &&
          (get lane "results" == strs [] && get lane "values" == strs [] ||
           get lane "results" == strs ["unit28-same"] && get lane "values" == strs [value i label])
      | _ => false

/-- C2 C3: one notice per settlement, in settlement order, naming the child that settled
and carrying its captured result; the parent's model receives the same. Each stage's
notices are the settlements so far, matching the lanes that have a result. -/
def c23 (i : Input) (o : Json) : Bool :=
  let all := (order i).map (notice i)
  get o "notices" == Json.arr all.toArray && get o "modelNotices" == Json.arr all.toArray &&
    (arr (get o "stages")).length == 3 &&
    ((arr (get o "stages")).zip [0, 1, 2]).all fun (s, n) => get s "notices" == Json.arr (all.take n).toArray &&
      get s "signals" == Json.arr #[]

def Spec (i : Input) (o : Answer) : Prop := (c1 i o && c23 i o) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit28.SiblingRules
