import Lean.Data.Json

/-! Independent judge for P1–P4 of `spec/approval/unit52-ptc-child-consent.md` on the Web
consent observation of `evidence/approval/unit52-ptc-child-consent/child-consent.e2e.ts`.
It reads the answers and the observation and does not use the semantic model.

Fixture facts: in Read Only mode the model calls `run_code` (`u52-root`) asking for
workspace write; its program calls `tools.write` (sub-call `u52-root:ptc:1`) to create
`consent.txt`, also asking for workspace write. The browser denies the program
(`deny-root`), or allows it and then denies (`deny-child`) or allows (`allow-child`) the
write. Frames report after each approval event the pending approvals (by call), the
decisions so far and whether the file exists. Controls report, at each approval and after
the turn ends and after a reload, whether the program's and the write's approval panels
are shown. -/

open Lean

namespace Unit52.ConsentRules

structure Input where
  mode : String
  deriving FromJson

abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def arr (j : Json) : List Json := (j.getArr?.toOption.map Array.toList).getD []
def strs (xs : List String) : Json := Json.arr (xs.map Json.str).toArray
def yes : Json := toJson true
def no : Json := toJson false
def pair (a b : String) : Json := Json.arr #[Json.str a, Json.str b]
def frame (pending : List String) (decided : List Json) (written : Bool) : Json :=
  Json.mkObj [("pending", strs pending), ("decided", Json.arr decided.toArray), ("written", toJson written)]
def bools (a b : Bool) : Json := toJson [a, b]

def Spec (i : Input) (o : Answer) : Prop :=
  (let root := "u52-root"
   let child := "u52-root:ptc:1"
   let parentOk := i.mode != "deny-root"
   let childOk := i.mode == "allow-child"
   let outcome (b : Bool) := if b then "allowed-once" else "rejected"
   let rootDecision := pair root (outcome parentOk)
   let childDecision := pair child (outcome childOk)
   -- P1: the program asks first; only an allowed program runs and its write asks again.
   let frames := if parentOk then
       [frame [root] [] false, frame [] [rootDecision] false, frame [child] [rootDecision] false,
        frame [] [rootDecision, childDecision] false, frame [] [rootDecision, childDecision] childOk]
     else [frame [root] [] false, frame [] [rootDecision] false, frame [] [rootDecision] false]
   let controls := (if parentOk then [bools true false, bools false true] else [bools true false]) ++
     [bools false false, bools false false]
   get o "frames" == Json.arr frames.toArray && get o "controls" == Json.arr controls.toArray &&
     get o "asks" == strs (if parentOk then [root, child] else [root]) &&
     -- P2: one decision per approval, in order.
     get o "decisions" == strs (if parentOk then [outcome true, outcome childOk] else [outcome false]) &&
     get o "decisionsMatchAsks" == yes && get o "uniqueAsks" == yes &&
     get o "children" == (if parentOk then Json.arr #[strs ["write", child, root, root]] else Json.arr #[]) &&
     -- P4: nothing is written before the last answer; only an allowed write writes, once.
     get o "presentBeforeAnswer" == toJson (List.replicate (if parentOk then 2 else 1) false) &&
     get o "content" == (if childOk then Json.str "unit52 consent" else Json.null)) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit52.ConsentRules
