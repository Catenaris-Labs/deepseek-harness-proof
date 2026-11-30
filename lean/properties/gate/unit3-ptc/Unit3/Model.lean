/-
Semantic model of tool calls under the PTC executor (unit 3): rules P1-P7 in
../../../../spec/gate/unit3-ptc.md, on top of unit 1's gate (policy, approval, guards).

`semantics v` is what `smh check` runs and what the theorems are about.
`Model.LookupTiming.strict` (default): a call naming a tool that cannot execute (not
`run_code` at the root, or not executable for a sub-call) fails before any
policy, approval or guard. `Model.LookupTiming.late`: as unit 1 found (Q1), a call naming
no executable registration still passes policy, approval and guards first;
a visible tool that only the PTC presentation refuses is still refused first.
-/
import Model
import Lean.Data.Json
import Smh


/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Unit3

inductive Direct where
  | runCode | echo | ghost
  deriving DecidableEq, Repr

inductive PT where
  | echo | secret | ghost
  deriving DecidableEq, Repr

inductive Pre where
  | next | deny | ask
  deriving DecidableEq, Repr

inductive Mid where
  | none_ | hideEcho | shadowEcho | abort
  deriving DecidableEq, Repr

private def strEnum {α : Type} (table : List (String × α)) (j : Json) : Except String α := do
  let s ← j.getStr?
  match table.lookup s with
  | some a => pure a
  | none => throw s!"unexpected {s}"

instance : FromJson Direct := ⟨strEnum [("run_code", .runCode), ("echo", .echo), ("ghost", .ghost)]⟩

instance : FromJson PT := ⟨strEnum [("echo", .echo), ("secret", .secret), ("ghost", .ghost)]⟩

instance : FromJson Pre := ⟨strEnum [("next", .next), ("deny", .deny), ("ask", .ask)]⟩

instance : FromJson Mid := ⟨strEnum [("none", .none_), ("hideEcho", .hideEcho), ("shadowEcho", .shadowEcho), ("abort", .abort)]⟩

/-- `approval`: true is `allowed-once`, false is `rejected`. -/
structure PtcInput where
  direct : Direct
  program : List PT
  secretHidden : Bool
  preEcho : Pre
  preRunCode : Pre
  approval : Bool
  guardEcho : Bool
  midway : Mid

instance : FromJson PtcInput where
  fromJson? j := do
    return {
      direct := ← fromJson? (← j.getObjVal? "direct")
      program := ← fromJson? (← j.getObjVal? "program")
      secretHidden := ← fromJson? (← j.getObjVal? "secretHidden")
      preEcho := ← fromJson? (← j.getObjVal? "preEcho")
      preRunCode := ← fromJson? (← j.getObjVal? "preRunCode")
      approval := (← (← j.getObjVal? "approval").getStr?) == "allowed-once"
      guardEcho := ← fromJson? (← j.getObjVal? "guardEcho")
      midway := ← fromJson? (← j.getObjVal? "midway")
    }

/-- How one call through the gate ends. -/
inductive PtcGateOutcome where
  | ran
  | unknownTool
  | policyDenied
  | approvalRejected
  | guardDenied
  deriving DecidableEq, Repr

def PtcGateOutcome.code : PtcGateOutcome → Option String
  | .ran | .guardDenied => none
  | .unknownTool => some "UNKNOWN_TOOL"
  | .policyDenied => some "POLICY_DENIED"
  | .approvalRejected => some "APPROVAL_REJECTED"

/-- What the listeners saw, in order. -/
structure PtcTrace where
  policy : List String := []
  guard : List String := []
  asked : List String := []
  starts : List String := []
  settles : List (String × Option String) := []

def mark (name : String) (nested : Bool) : String := if nested then name ++ "*" else name

/-- The policy decision for a call name. -/
def decision (i : PtcInput) (name : String) : Pre :=
  if name == "echo" then i.preEcho else if name == "run_code" then i.preRunCode else .next

/-- Unit 1's gate (R1-R8) for one call that the executor did not refuse.
`executable` is whether a registration can run under this name. -/
def gate (v : Model.LookupTiming) (i : PtcInput) (name : String) (nested executable : Bool) (t : PtcTrace) : PtcGateOutcome × PtcTrace :=
  if !executable && v == .strict then (.unknownTool, t) else
  let m := mark name nested
  let t := { t with policy := t.policy ++ [m] }
  let afterPolicy : Option PtcGateOutcome × PtcTrace :=
    match decision i name with
    | .deny => (some .policyDenied, t)
    | .ask =>
      let t := { t with asked := t.asked ++ [m] }
      if i.approval then (none, t) else (some .approvalRejected, t)
    | .next => (none, t)
  match afterPolicy with
  | (some o, t) => (o, t)
  | (none, t) =>
    let t := { t with guard := t.guard ++ [m] }
    if i.guardEcho && name == "echo" then (.guardDenied, t)
    else if !executable then (.unknownTool, t)
    else (.ran, t)

def PT.name : PT → String
  | .echo => "echo" | .secret => "secret" | .ghost => "ghost"

/-- P4: the program has a binding for the tool (built when the program starts). -/
def bound (i : PtcInput) : PT → Bool  -- P4
  | .echo => true
  | .secret => !i.secretHidden
  | .ghost => false

structure Sub where
  status : String
  ran : Bool
  deriving DecidableEq, Repr

/-- One program call, given whether `echo` was restricted and whether the run
was aborted before it (P3-P7). -/
def sub (v : Model.LookupTiming) (i : PtcInput) (echoHidden aborted : Bool) (p : PT) (t : PtcTrace) : Sub × PtcTrace :=  -- P3 P6
  if !bound i p then (⟨"unbound", false⟩, t)
  else if aborted then (⟨"error", false⟩, t)
  else
    let t := { t with starts := t.starts ++ [p.name] }
    let executable := !(p == .echo && echoHidden)
    let (o, t) := gate v i p.name true executable t
    let t := { t with settles := t.settles ++ [(p.name, o.code)] }
    (if o == .ran then ⟨"ok", true⟩ else ⟨"error", false⟩, t)

/-- Run the program; `midway` acts before the call at index 1. -/
def runProgram (v : Model.LookupTiming) (i : PtcInput) : Nat → Bool → Bool → List PT → PtcTrace → List Sub × PtcTrace × Bool  -- P5
  | _, _, aborted, [], t => ([], t, aborted)
  | k, echoHidden, aborted, p :: rest, t =>
    -- P5: a restriction or a same-name replacement ends the admitted registration.
    let echoHidden := echoHidden || (k == 1 && (i.midway == .hideEcho || i.midway == .shadowEcho))
    let aborted := aborted || (k == 1 && i.midway == .abort)
    let (s, t) := sub v i echoHidden aborted p t
    let (ss, t, a) := runProgram v i (k + 1) echoHidden aborted rest t
    (s :: ss, t, a)

structure PtcOutput extends Model.ToolResultStatus where
  programRan : Bool
  subs : List Sub
  trace : PtcTrace

instance : ToJson PtcOutput where
  toJson o := Json.mkObj [
    ("isError", toJson o.isError),
    ("code", match o.code with | none => Json.null | some c => Json.str c),
    ("programRan", toJson o.programRan),
    ("subs", Json.arr (o.subs.map fun s => Json.mkObj [("status", Json.str s.status), ("ran", toJson s.ran)]).toArray),
    ("policySaw", toJson o.trace.policy),
    ("guardSaw", toJson o.trace.guard),
    ("asked", toJson o.trace.asked),
    ("starts", toJson o.trace.starts),
    ("settles", Json.arr (o.trace.settles.map fun (n, c) =>
      Json.mkObj [("name", Json.str n), ("code", match c with | none => Json.null | some c => Json.str c)]).toArray),
  ]

def failed (o : PtcGateOutcome) (t : PtcTrace) : PtcOutput := ⟨⟨true, o.code⟩, false, [], t⟩

def semantics (v : Model.LookupTiming) (i : PtcInput) : PtcOutput :=  -- P1 P2 P7
  match i.direct with
  -- P1: a visible tool other than `run_code` is refused by the executor before policy.
  | .echo => failed .unknownTool {}
  -- P1: a name with no registration; under `late` it passes the gate first.
  | .ghost => let (o, t) := gate v i "ghost" false false {}; failed o t
  -- P2: `run_code` passes the gate, then runs the program.
  | .runCode =>
    match gate v i "run_code" false true {} with
    | (.ran, t) =>
      let (subs, t, aborted) := runProgram v i 0 false false i.program t
      -- P7: a cancelled run reports `abort`, and `run_code` returns ABORTED.
      if aborted then ⟨⟨true, some "ABORTED"⟩, true, subs, t⟩ else ⟨⟨false, none⟩, true, subs, t⟩
    | (o, t) => failed o t

end Unit3
