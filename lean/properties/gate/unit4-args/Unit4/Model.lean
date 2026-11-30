/-
Unit 4: what runs must be what is logged and what observers see
(DeepSeek Harness 2e39e70). Written from `../../../../spec/gate/unit4-args.md`, rule A4, which follows
from A1–A3.

The rules say what must hold, not how a rewrite attempt is handled (ignored,
thrown, failed call), so this is a judge: `Spec input output` is decidable and
`judge` reports the first violated clause. The theorems state A4 in terms of
`Spec`, so a run the judge accepts satisfies them.
-/
import Model
import Lean.Data.Json


/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Unit4

attribute [local simp] Model.executableAt

inductive ArgumentEdit | keep | replaceArgs | mutateArgs | replaceName
  deriving DecidableEq, Repr

instance : FromJson ArgumentEdit where
  fromJson? j := do
    match ← j.getStr? with
    | "keep" => pure .keep
    | "replaceArgs" => pure .replaceArgs
    | "mutateArgs" => pure .mutateArgs
    | "replaceName" => pure .replaceName
    | s => throw s!"unknown action {s}"

structure ArgumentInput where
  pre : ArgumentEdit
  guard : ArgumentEdit
  wrapper : ArgumentEdit
  post : ArgumentEdit
  deriving FromJson, Repr

structure ArgumentOutput extends Model.ToolResultStatus where
  executedTool : Option String
  executedText : Option String
  loggedTool : Option String
  loggedText : Option String
  observedTool : Option String
  observedText : Option String
  renderedText : Option String
  deriving FromJson, Repr

/-- The call the model sent (RULES.md: `echo {"text":"hi"}`). -/
def sentTool : String := "echo"

def sentText : String := "hi"

def allKeep (i : ArgumentInput) : Bool :=
  i.pre == .keep && i.guard == .keep && i.wrapper == .keep && i.post == .keep

/-- Each clause of A4 with the reason reported when it fails. -/
def clauses (i : ArgumentInput) (o : ArgumentOutput) : List (Bool × String) := [  -- A1 A2 A3 A4 Q3
  (o.loggedTool == some sentTool && o.loggedText == some sentText,
    "the tool/call log does not record the call the model sent"),
  (o.executedTool.isNone || (o.executedTool == o.loggedTool && o.executedText == o.loggedText),
    s!"executed {repr o.executedTool} {repr o.executedText} but logged {repr o.loggedTool} {repr o.loggedText}"),
  (o.observedTool == o.loggedTool && o.observedText == o.loggedText,
    s!"tools/result observer saw {repr o.observedTool} {repr o.observedText} but the log has {repr o.loggedTool} {repr o.loggedText}"),
  (o.renderedText.isNone || o.renderedText == o.loggedText,
    s!"the model is shown {repr o.renderedText} for a call logged with {repr o.loggedText}"),
  (!allKeep i || (o.executedTool == some sentTool && o.executedText == some sentText && !o.isError),
    "with no extension acting, the call did not run as sent")]

def judge (i : ArgumentInput) (o : ArgumentOutput) : Option String :=
  ((clauses i o).find? (!·.1)).map (·.2)

/-- Ordinary Native and PTC child calls. Opaque reference fields encode
    equality to the submitted agent, tool set, and transport token. -/
structure IdentityCase where
  nested : Bool
  callId : Model.ToolCallId
  argument : Json
  deriving FromJson

structure AuditCall where
  id : Model.ToolCallId
  name : Model.ToolName
  text : Json
  deriving ToJson

structure IdentityVisit where
  stage : String
  callId : Model.ToolCallId
  root : Model.ToolCallId
  name : Model.ToolName
  text : Json
  schemaName : Option String
  agent : Bool
  toolSet : Bool
  parentMatches : Bool
  deriving ToJson

/-- Project Native selection and the selected definition's input check to the
    entry of the user-provided body. A lookup may find no definition. -/
def checkedBody {δ : Type} (lookup : String → Option δ) (accepts : δ → Json → Bool)
    (name : String) (arg : Json) : Option δ :=
  Model.executableAt lookup accepts name arg

/-- The ordinary fixture registers one echo definition with a required string. -/
def echoEntry (i : IdentityCase) : Option String :=
  checkedBody (fun n => if n = sentTool then some sentTool else none)
    (fun _ arg => arg.getStr?.isOk) sentTool i.argument

def acceptsArgs (i : IdentityCase) : Bool := (echoEntry i).isSome

def auditCall (i : IdentityCase) : AuditCall :=
  ⟨if i.nested then Model.childId i.callId 1 else i.callId, "echo", i.argument⟩

def identityVisits (i : IdentityCase) : List IdentityVisit :=
  let a := auditCall i
  let visit := fun stage name => IdentityVisit.mk stage a.id i.callId name a.text
    (if i.nested then some a.name else none) true true true
  [visit "policy" a.name] ++ (echoEntry i).toList.map (visit "body") ++ [visit "result" a.name]

def identityPlan (i : IdentityCase) : Json :=
  let a := auditCall i
  let errorCode : Option String := if acceptsArgs i then none else some "INVALID_ARGS"
  let lineage := [i.callId, i.callId, a.id]
  Json.mkObj [("visits", toJson (identityVisits i)), ("success", toJson (acceptsArgs i)),
    ("errorCode", toJson errorCode), ("audit", toJson (if i.nested then [a,a] else [a])),
    ("auditLineage", toJson (if i.nested then [lineage, lineage] else []))]

/-- Unit 4's judge receives separate fields from the journal, body and
    result observer, including the possibility that no body was entered. -/
def auditMatches (o : ArgumentOutput) : Bool :=
  Model.auditBinding (o.loggedTool, o.loggedText)
    (o.executedTool.map fun t => (some t, o.executedText)) (o.observedTool, o.observedText)

/-- Project the session visit to the same name/argument columns read by the
    real judge. Rendered text and error status belong to its other clauses. -/
def visitOutput (v : Model.DispatchVisit) (failed : Bool) (rendered : Option String) : ArgumentOutput :=
  ⟨⟨failed,none⟩, v.entered.map Model.CallHead.name, v.entered.map Model.CallHead.args,
    some v.logged.name, some v.logged.args, some v.observed.name, some v.observed.args, rendered⟩

end Unit4
