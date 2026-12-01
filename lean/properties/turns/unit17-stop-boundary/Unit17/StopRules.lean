import Lean.Data.Json

/-! Independent judge for S1–S4 of `spec/turns/unit17-stop-boundary.md` on the Web stop
observation of `evidence/turns/unit17-stop-boundary/stop-boundary.e2e.ts`. It reads the
scenario and the observation and does not use the semantic model.

Fixture facts: the model first asks for a baseline Bash call that writes `baseline`.
Its second response streams the text `UNIT17_ALREADY_VISIBLE` and then, in the tool
scenarios, a target call that needs approval (it writes `started`, waits and would then
write `too-late`) and a follower call; in `lateText` and `lateTool` the response is held
after the prefix and released after the stop with `UNIT17_LATE_TEXT` or the end of a late
tool block. The original approval reply is delivered again after the stop in the tool
scenarios (`lateReply`). Checkpoints report the text deltas sent to the Web, the turn's
signal, approval requests and decisions, target and follower writes, the target's result
codes and the turn endings. -/

open Lean

namespace Unit17.StopRules

structure Input where
  scenario : String
  deriving FromJson

abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def arr (j : Json) : List Json := (j.getArr?.toOption.map Array.toList).getD []
def strs (xs : List String) : Json := Json.arr (xs.map Json.str).toArray
def yes : Json := toJson true
def nat (n : Nat) : Json := toJson n

def prefixText := "UNIT17_ALREADY_VISIBLE"
def lateText := "UNIT17_LATE_TEXT"

def modelCase (i : Input) : Bool := i.scenario == "lateText" || i.scenario == "lateTool"

/-- S1: a call stopped before it started never runs; the pending request is withdrawn,
an earlier approval keeps its audit, and the late reply decides nothing. -/
def s1 (i : Input) (o : Json) : Bool :=
  match i.scenario with
  | "pendingApproval" =>
      get o "beforeApproval" == strs [] && get o "afterApproval" == strs ["cancelled"] &&
      get o "targetAfter" == strs [] && get o "toolCode" == Json.str "ABORTED_BEFORE_DISPATCH" &&
      get o "processGone" == Json.null
  | "beforeDispatch" =>
      get o "beforeApproval" == strs ["allowed-once"] && get o "afterApproval" == strs ["allowed-once"] &&
      get o "targetAfter" == strs [] && get o "toolCode" == Json.str "ABORTED_BEFORE_DISPATCH" &&
      get o "processGone" == Json.null
  | _ => true

/-- S2: the started foreground command is ended and drained; its write stays, its
second write never happens, and its undispatched sibling is skipped. -/
def s2 (i : Input) (o : Json) : Bool :=
  if i.scenario != "running" then true else
  get o "afterApproval" == strs ["allowed-once"] && get o "targetBefore" == strs ["started"] &&
    get o "targetAfter" == strs ["started"] && get o "processGone" == yes &&
    get o "toolCode" == Json.str "ABORTED"

/-- S1 S2 in every tool scenario: nothing after the stop runs, the completed baseline
call keeps its effect, and the late reply is delivered but does not dispatch. -/
def effects (i : Input) (o : Json) : Bool :=
  get o "followerWrites" == nat 0 && get o "baselineBefore" == strs ["baseline"] &&
    get o "baselineAfter" == strs ["baseline"] &&
    if modelCase i then get o "toolCode" == Json.null && get o "followerCode" == Json.null &&
      get o "targetAfter" == strs []
    else get o "followerCode" == Json.str "ABORTED_BEFORE_DISPATCH" && get o "lateApprovalDelivered" == yes

/-- S3: late model output is ignored and the delivered prefix stays visible, before and
after a reload; a streamed prefix is kept in an `interrupted` message; nothing resumes
the turn. -/
def s3 (i : Input) (o : Json) : Bool :=
  get o "assistantText" == strs [prefixText] && get o "visibleBefore" == yes && get o "visibleAfter" == yes &&
    get o "visibleAfterReload" == yes && get o "modelCalls" == nat 2 &&
    (!modelCase i || (get o "interrupted" == yes &&
      get o "lateModelAttempt" == Json.str (if i.scenario == "lateText" then "text" else "tool"))) &&
    (arr (get o "steps")).all fun c => get c "text" == strs [prefixText]

/-- S4: the stop is accepted and the turn ends once, `aborted` by `user`, after the
results it drained. -/
def s4 (_ : Input) (o : Json) : Bool :=
  get o "stopAccepted" == yes && get o "endKind" == Json.str "aborted" && get o "endCause" == Json.str "user" &&
    get o "endings" == nat 1 &&
    (arr (get o "steps")).all (fun c =>
      (arr (get c "ends")).length ≤ 1 && (arr (get c "ends")).all (· == Json.str "aborted:user") &&
      -- A turn end is recorded only once the target's result, if any, is.
      ((arr (get c "ends")).isEmpty || get o "toolCode" == Json.null || !(arr (get c "results")).isEmpty)) &&
    match (arr (get o "steps")).getLast? with
    | some c => (arr (get c "ends")).length == 1
    | none => false

def Spec (i : Input) (o : Answer) : Prop := (s1 i o && s2 i o && effects i o && s3 i o && s4 i o) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit17.StopRules
