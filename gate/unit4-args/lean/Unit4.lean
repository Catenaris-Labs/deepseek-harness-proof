/-
Unit 4: what runs must be what is logged and what observers see
(DeepSeek Harness 2e39e70). Written from `../RULES.md`, rule A4, which follows
from A1–A3.

The rules say what must hold, not how a rewrite attempt is handled (ignored,
thrown, failed call), so this is a judge: `Spec input output` is decidable and
`judge` reports the first violated clause. The theorems state A4 in terms of
`Spec`, so a run the judge accepts satisfies them.
-/
import Lean.Data.Json

open Lean

namespace Unit4

inductive Action | keep | replaceArgs | mutateArgs | replaceName
  deriving DecidableEq, Repr

instance : FromJson Action where
  fromJson? j := do
    match ← j.getStr? with
    | "keep" => pure .keep
    | "replaceArgs" => pure .replaceArgs
    | "mutateArgs" => pure .mutateArgs
    | "replaceName" => pure .replaceName
    | s => throw s!"unknown action {s}"

structure Input where
  pre : Action
  guard : Action
  wrapper : Action
  post : Action
  deriving FromJson, Repr

structure Output where
  executedTool : Option String
  executedText : Option String
  loggedTool : Option String
  loggedText : Option String
  observedTool : Option String
  observedText : Option String
  renderedText : Option String
  isError : Bool
  code : Option String
  deriving FromJson, Repr

/-- The call the model sent (RULES.md: `echo {"text":"hi"}`). -/
def sentTool : String := "echo"
def sentText : String := "hi"

def allKeep (i : Input) : Bool :=
  i.pre == .keep && i.guard == .keep && i.wrapper == .keep && i.post == .keep

/-- Each clause of A4 with the reason reported when it fails. -/
def clauses (i : Input) (o : Output) : List (Bool × String) := [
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

def Spec (i : Input) (o : Output) : Prop := (clauses i o).all (·.1) = true

instance (i : Input) (o : Output) : Decidable (Spec i o) := by unfold Spec; infer_instance

def judge (i : Input) (o : Output) : Option String :=
  ((clauses i o).find? (!·.1)).map (·.2)

theorem judge_none_iff (i : Input) (o : Output) : judge i o = none ↔ Spec i o := by
  simp [judge, Spec, List.find?_eq_none, List.all_eq_true]

/-- A4: whatever the extensions do, a call that ran is the call that was logged. -/
theorem ran_as_logged (i : Input) (o : Output) (h : Spec i o) (t : String)
    (hr : o.executedTool = some t) :
    o.executedTool = o.loggedTool ∧ o.executedText = o.loggedText := by
  simp [Spec, clauses, hr] at h
  obtain ⟨_, h2, _⟩ := h
  simp_all

/-- A4: what ran is what the model sent. -/
theorem ran_as_sent (i : Input) (o : Output) (h : Spec i o) (t : String)
    (hr : o.executedTool = some t) :
    t = sentTool ∧ o.executedText = some sentText := by
  have ⟨h1, h2⟩ := ran_as_logged i o h t hr
  simp [Spec, clauses] at h
  obtain ⟨⟨hl1, hl2⟩, _⟩ := h
  constructor
  · rw [hr, hl1] at h1; simpa using h1
  · rw [h2, hl2]

/-- A4: observers always see the logged call. -/
theorem observed_as_logged (i : Input) (o : Output) (h : Spec i o) :
    o.observedTool = o.loggedTool ∧ o.observedText = o.loggedText := by
  simp [Spec, clauses] at h
  obtain ⟨_, _, h3, _⟩ := h
  simpa using h3

/-- Ordinary Native and PTC child calls. Opaque reference fields encode
    equality to the submitted agent, tool set, and transport token. -/
structure IdentityCase where
  nested : Bool
  callId : String
  argument : Json
  deriving FromJson

structure AuditCall where
  id : String
  name : String
  text : Json
  deriving ToJson

structure IdentityVisit where
  stage : String
  callId : String
  root : String
  name : String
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
  (lookup name).filter fun d => accepts d arg

/-- When can all body entries agree with the definition expected from the log?
    This allows the dispatch lookup to be independent of that expectation.
    An invisible tool or a schema admitting no inputs produces no body evidence. -/
theorem all_entries_match_iff (lookup : String → Option δ) (accepts : δ → Json → Bool)
    (name : String) (expected : δ) :
    (∀ arg actual, checkedBody lookup accepts name arg = some actual → actual = expected) ↔
      ∀ d, lookup name = some d → d = expected ∨ ∀ arg, accepts d arg = false := by
  constructor
  · intro agrees d found
    by_cases same : d = expected
    · exact Or.inl same
    · refine Or.inr fun arg => ?_
      cases valid : accepts d arg with
      | false => rfl
      | true => exact False.elim (same (agrees arg d (by simp [checkedBody, found, valid])))
  · intro contract arg actual entered
    cases found : lookup name with
    | none => simp [checkedBody, found] at entered
    | some d =>
      obtain ⟨rfl, valid⟩ : d = actual ∧ accepts actual arg = true := by
        simpa [checkedBody, found] using entered
      rcases contract d found with same | never
      · exact same
      · simp [never arg] at valid

/-- The ordinary fixture registers one echo definition with a required string. -/
def echoEntry (i : IdentityCase) : Option String :=
  checkedBody (fun n => if n = sentTool then some sentTool else none)
    (fun _ arg => arg.getStr?.isOk) sentTool i.argument

def acceptsArgs (i : IdentityCase) : Bool := (echoEntry i).isSome

def auditCall (i : IdentityCase) : AuditCall :=
  ⟨if i.nested then i.callId ++ ":ptc:1" else i.callId, "echo", i.argument⟩

def identityVisits (i : IdentityCase) : List IdentityVisit :=
  let a := auditCall i
  let visit := fun stage name => IdentityVisit.mk stage a.id i.callId name a.text
    (if i.nested then some a.name else none) true true true
  [visit "policy" a.name] ++ (echoEntry i).toList.map (visit "body") ++ [visit "result" a.name]

/-- The audit carries the public ID/name/arguments. Reference equality is
    measured separately against the scheduling input at each visit. -/
def VisitBound (i : IdentityCase) (v : IdentityVisit) : Prop :=
  AuditCall.mk v.callId v.name v.text = auditCall i ∧ v.root = i.callId ∧
    v.agent = true ∧ v.toolSet = true ∧ v.parentMatches = true

theorem identity_visit_matches_audit (i : IdentityCase) (v : IdentityVisit)
    (visited : v ∈ identityVisits i) : VisitBound i v := by
  have agrees := (all_entries_match_iff (fun n => if n = sentTool then some sentTool else none)
    (fun _ (arg : Json) => arg.getStr?.isOk) sentTool sentTool).2 (by simp)
  cases found : echoEntry i with
  | none => simp [identityVisits, found] at visited; rcases visited with rfl | rfl <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | some d =>
    have same : d = sentTool := agrees i.argument d found
    subst d
    simp [identityVisits, found] at visited
    rcases visited with rfl | rfl | rfl <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem differing_identity_breaks_binding (i : IdentityCase) (v : IdentityVisit)
    (changed : v.callId ≠ (auditCall i).id ∨ v.root ≠ i.callId ∨
      v.agent = false ∨ v.toolSet = false ∨ v.parentMatches = false) : ¬ VisitBound i v := by
  intro ⟨audit, root, agent, toolSet, parent⟩
  have id := congrArg AuditCall.id audit
  rcases changed with h | h | h | h | h
  · exact h id
  · exact h root
  all_goals simp_all

theorem invalid_args_exclude_body (i : IdentityCase) (invalid : acceptsArgs i = false)
    (v : IdentityVisit) (visited : v ∈ identityVisits i) : v.stage ≠ "body" := by
  have missing : echoEntry i = none := by simpa [acceptsArgs] using invalid
  simp [identityVisits, missing] at visited
  rcases visited with h | h <;> subst v
  · exact (by decide : "policy" ≠ "body")
  · exact (by decide : "result" ≠ "body")

def identityPlan (i : IdentityCase) : Json :=
  let a := auditCall i
  let errorCode : Option String := if acceptsArgs i then none else some "INVALID_ARGS"
  let lineage := [i.callId, i.callId, a.id]
  Json.mkObj [("visits", toJson (identityVisits i)), ("success", toJson (acceptsArgs i)),
    ("errorCode", toJson errorCode), ("audit", toJson (if i.nested then [a,a] else [a])),
    ("auditLineage", toJson (if i.nested then [lineage, lineage] else []))]

end Unit4
