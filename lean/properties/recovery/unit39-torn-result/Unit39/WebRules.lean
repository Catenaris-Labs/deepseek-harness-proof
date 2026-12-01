import Lean.Data.Json

/-! Independent judge for T4 of `spec/recovery/unit39-torn-result.md` (and the T1–T3
outcome it rests on) on the Web observation of
`evidence/recovery/unit39-torn-result/torn-result.e2e.ts`. It reads the approval mode and
the observation and does not use the semantic model.

Fixture facts: call `u39-old` asks for approval, is allowed, runs once in the first Host
and returns `RESULT_ALPHA`. The log is then cut: the result's line is torn, except in
`preserve`, where the result line is complete and only the next line is torn. The second
Host recovers the log; the prompt is retried; a review prompt makes the model propose the
same tool again as `u39-new` (not in `preserve`), which the browser allows (`allow`) or
denies (`deny`). A third Host reads the final log. Frames report after each stage the
old call's results, the approvals asked and decided, and which calls ran. A result's
source is `call` when it cites `u39-old`'s `tool/call`. -/

open Lean

namespace Unit39.WebRules

structure Input where
  mode : String
  deriving FromJson

abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def arr (j : Json) : List Json := (j.getArr?.toOption.map Array.toList).getD []
def strs (xs : List String) : Json := Json.arr (xs.map Json.str).toArray
def nat (n : Nat) : Json := toJson n
def yes : Json := toJson true

def slot (outcome : String) : Json :=
  Json.mkObj [("callId", Json.str "u39-old"), ("source", Json.str "call"), ("outcome", Json.str outcome)]

/-- T1–T3: a torn result line is not a result; recovery settles the call as unknown,
citing its start, and every later boot reads the same; a complete result line is kept. -/
def recovered (i : Input) (o : Json) : Bool :=
  let keep := i.mode == "preserve"
  let outcome := if keep then "success" else "unknown"
  get o "saved" == (if keep then slot "success" else Json.null) &&
    get o "passive" == slot outcome && get o "persisted" == slot outcome && get o "lastBoot" == slot outcome &&
    get o "sawUnknown" == toJson (!keep)

/-- T4: the unknown call is not re-run; a new proposal is a new call that needs its own
approval, and only an allowed one runs, once, in the recovered Host. -/
def t4 (i : Input) (o : Json) : Bool :=
  let keep := i.mode == "preserve"
  let allow := i.mode == "allow"
  get o "oldGranted" == yes && get o "freshDistinct" == toJson (!keep) &&
    get o "decisions" == strs (["allowed-once"] ++ (if keep then [] else [if allow then "allowed-once" else "rejected"])) &&
    get o "beforeWake" == nat 1 && get o "beforeAnswer" == nat 1 &&
    get o "executions" == strs (["u39-old"] ++ (if allow then ["u39-new"] else [])) &&
    get o "hosts" == strs (["first"] ++ (if allow then ["second"] else [])) &&
    get o "modelRequests" == nat (if keep then 3 else 4) &&
    (arr (get o "frames")).all fun f =>
      ((arr (get f "effects")).filter (· == Json.str "u39-old")).length ≤ 1 &&
      (arr (get f "old")).length ≤ 1 && (arr (get f "effects")).length ≤ (arr (get f "decisions")).length

def Spec (i : Input) (o : Answer) : Prop := (recovered i o && t4 i o) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit39.WebRules
