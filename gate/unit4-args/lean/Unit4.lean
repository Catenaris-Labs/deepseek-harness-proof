/-
Unit 4: what runs must be what is logged and what observers see
(DeepSeek Harness 2e39e70). Written from `../RULES.md`, rule A4, which follows
from A1–A3.

The rules say what must hold, not how a rewrite attempt is handled (ignored,
thrown, failed call), so this is a judge: `Spec input output` is decidable and
`judge` reports the first violated clause. The theorems state A4 in terms of
`Spec`, so a run the judge accepts satisfies them.
-/
import Model
import Lean.Data.Json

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
def clauses (i : ArgumentInput) (o : ArgumentOutput) : List (Bool × String) := [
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

def Spec (i : ArgumentInput) (o : ArgumentOutput) : Prop := (clauses i o).all (·.1) = true

instance (i : ArgumentInput) (o : ArgumentOutput) : Decidable (Spec i o) := by unfold Spec; infer_instance

def judge (i : ArgumentInput) (o : ArgumentOutput) : Option String :=
  ((clauses i o).find? (!·.1)).map (·.2)

theorem judge_none_iff (i : ArgumentInput) (o : ArgumentOutput) : judge i o = none ↔ Spec i o := by
  simp [judge, Spec, List.find?_eq_none, List.all_eq_true]

/-- A4: whatever the extensions do, a call that ran is the call that was logged. -/
theorem ran_as_logged (i : ArgumentInput) (o : ArgumentOutput) (h : Spec i o) (t : String)
    (hr : o.executedTool = some t) :
    o.executedTool = o.loggedTool ∧ o.executedText = o.loggedText := by
  simp [Spec, clauses, hr] at h
  obtain ⟨_, h2, _⟩ := h
  simp_all

/-- A4: what ran is what the model sent. -/
theorem ran_as_sent (i : ArgumentInput) (o : ArgumentOutput) (h : Spec i o) (t : String)
    (hr : o.executedTool = some t) :
    t = sentTool ∧ o.executedText = some sentText := by
  have ⟨h1, h2⟩ := ran_as_logged i o h t hr
  simp [Spec, clauses] at h
  obtain ⟨⟨hl1, hl2⟩, _⟩ := h
  constructor
  · rw [hr, hl1] at h1; simpa using h1
  · rw [h2, hl2]

/-- A4: observers always see the logged call. -/
theorem observed_as_logged (i : ArgumentInput) (o : ArgumentOutput) (h : Spec i o) :
    o.observedTool = o.loggedTool ∧ o.observedText = o.loggedText := by
  simp [Spec, clauses] at h
  obtain ⟨_, _, h3, _⟩ := h
  simpa using h3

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
  ⟨if i.nested then Model.childId i.callId 1 else i.callId, "echo", i.argument⟩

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

/-- Unit 4's judge receives separate fields from the journal, body and
    result observer, including the possibility that no body was entered. -/
def auditMatches (o : ArgumentOutput) : Bool :=
  Model.auditBinding (o.loggedTool, o.loggedText)
    (o.executedTool.map fun t => (some t, o.executedText)) (o.observedTool, o.observedText)

theorem accepted_audit_matches (i : ArgumentInput) (o : ArgumentOutput) (ok : judge i o = none) :
    auditMatches o = true := by
  have spec := (judge_none_iff i o).mp ok
  obtain ⟨obsName, obsText⟩ := observed_as_logged i o spec
  cases body : o.executedTool with
  | none => simp [auditMatches, Model.auditBinding, obsName, obsText, body]
  | some t =>
    obtain ⟨name, text⟩ := ran_as_logged i o spec t body
    simp [auditMatches, Model.auditBinding, obsName, obsText, ← name, text, body]

theorem different_binding_rejected (i : ArgumentInput) (o : ArgumentOutput) (different : auditMatches o = false) :
    judge i o ≠ none := fun h => Bool.noConfusion (different.symm.trans (accepted_audit_matches i o h))

/-- Project the session visit to the same name/argument columns read by the
    real judge. Rendered text and error status belong to its other clauses. -/
def visitOutput (v : Model.DispatchVisit) (failed : Bool) (rendered : Option String) : ArgumentOutput :=
  ⟨⟨failed,none⟩, v.entered.map Model.CallHead.name, v.entered.map Model.CallHead.args,
    some v.logged.name, some v.logged.args, some v.observed.name, some v.observed.args, rendered⟩

theorem session_visit_matches_judge_binding (v : Model.DispatchVisit) (failed : Bool) (rendered : Option String) :
    auditMatches (visitOutput v failed rendered) = v.bound := by
  obtain ⟨⟨ln,la⟩,entry,⟨oname,oa⟩⟩ := v
  cases entry with
  | none => simp [auditMatches,visitOutput,Model.DispatchVisit.bound,Model.auditBinding]
  | some h => cases h; simp [auditMatches,visitOutput,Model.DispatchVisit.bound,Model.auditBinding]

theorem unbound_session_visit_fails_judge (i : ArgumentInput) (v : Model.DispatchVisit)
    (failed : Bool) (rendered : Option String) (unbound : v.bound = false) :
    judge i (visitOutput v failed rendered) ≠ none := by
  apply different_binding_rejected
  rwa [session_visit_matches_judge_binding]

/-- The session records only the first dispatch visit for an open declaration. -/
theorem dispatchObservation (k : Model.CardOccurrence) (initial : Model.SessionState)
    (r : Model.RunSlot) (present : initial.runs k = some r)
    (live : r.phase = .running) (openCall : r.result = none) (fresh : initial.visits k = none)
    (before after : List Model.HeadAssignment) (enter : Model.CallHead → Bool) :
    let next := Model.sessionStep initial (.dispatch k before after enter)
    ∃ v, next.visits k = some v ∧ auditMatches (visitOutput v false none) = v.bound := by
  refine ⟨_,Model.dispatch_observation (checked := true) initial k r present fresh live openCall false before after enter,?_⟩
  exact session_visit_matches_judge_binding _ _ _

/-- Observe schema admission against the definition present in the live registry
    at each revision; a withdrawal immediately removes the possible body. -/
def registryAdmission (k : Model.CardOccurrence) (name : String) (arg : Json) (valid : Nat → Json → Bool) :
    Smh.Refinement (Model.sessionProtocol {} (fun rev => .signal k (.registry name rev)))
      (Model.currentValue (none : Option Nat)) where
  state s := checkedBody (s.surfaces k).definitions valid name arg
  event rev := some (rev.filter (fun v => valid v arg))
  init := rfl
  step s rev := by simp [Model.sessionProtocol,Model.sessionStep,Model.surfaceStep,Model.putAt,
    Model.currentValue,checkedBody]

theorem registryAdmissionMixed (k : Model.CardOccurrence) (name : String) (arg : Json) (valid : Nat → Json → Bool) :
    (Model.surfaceSlice k).Tracks ((registryAdmission k name arg valid).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

private def registryAdmissionDecoder (k : Model.CardOccurrence) (name : String) (arg : Json) (valid : Nat → Json → Bool) : Model.DecoderFor (registryAdmission k name arg valid) where
  read
    | .signal j (.registry nm val) => if j = k ∧ nm = name then some val else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; simp

def registryAdmissionExecution (k : Model.CardOccurrence) (name : String) (arg : Json) (valid : Nat → Json → Bool) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution (Model.surfaceSlice k) (registryAdmission k name arg valid) (registryAdmissionDecoder k name arg valid)) :=
  Model.protocolExecutionProjection (Model.surfaceSlice k) (registryAdmission k name arg valid) (registryAdmissionMixed k name arg valid) (registryAdmissionDecoder k name arg valid)

theorem registryAdmissionInHost (k : Model.CardOccurrence) (name : String) (arg : Json) (valid : Nat → Json → Bool) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (registryAdmissionExecution k name arg valid)) :=
  Model.replayInHost _

end Unit4
