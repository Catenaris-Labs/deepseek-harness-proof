import Model
import Lean.Data.Json

/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Unit37

attribute [local simp] Model.boundTo

abbrev Identity := Model.ToolExecutionIdentity

inductive Edit where
  | callId (v : Model.ToolCallId) | agent (v : Nat) | toolSet (v : Nat)
  deriving DecidableEq

def applyEdit (i : Identity) : Edit → Identity
  | .callId v => { i with callId := v }
  | .agent v => { i with agent := v }
  | .toolSet v => { i with toolSet := v }

/-- A changed identity needs a separate approval. A denial never authorizes a body. -/
def authorized (grant : Bool) (approved actual : Identity) : Bool :=
  Model.boundTo grant approved actual

/-- Fields available on a root approval request in the Session journal. -/
def auditKey (i : Identity) := (i.session, i.callId)

structure HookVisit extends Model.ToolVisit String Identity where
  locked : List Bool  -- callId, agent, toolSet
  deriving FromJson

/-- The observed stages must retain the policy identity. Only a grant may reach a body. -/
def stageBinding (visits : List HookVisit) (i : Identity) (grant : Bool) : Bool :=
  visits.all fun v => decide (v.identity = i) && (v.stage != "body" || authorized grant i v.identity)

structure HookIdentityTrace where
  session : Model.SessionId
  declared : Model.ToolCallId
  started : Model.ToolCallId
  asked : Model.ToolCallId
  requestId : Model.ApprovalId
  decisionId : Model.ApprovalId
  outcome : Model.ApprovalOutcomeText
  resultId : Model.ToolCallId
  startSeq : Nat
  askSeq : Nat
  decisionSeq : Nat
  endSeq : Nat
  sources : List Model.JournalSeq
  failed : Model.ToolResultFailed
  approvalAgent : Nat
  approvalCall : Model.ToolCallId
  approvalSession : Model.SessionId
  visits : List HookVisit
  terminalWritesRejected : List Bool
  deriving FromJson

def judge (mode : String) (o : HookIdentityTrace) : Option String := Id.run do
  let some first := o.visits.head? | return some "missing visits"
  let i := first.identity
  let grant := o.outcome == "allowed-once"
  if !grant && o.outcome != "rejected" then return some "unexpected decision"
  if i.agent == 0 || i.toolSet == 0 || i.session != o.session || i.callId != o.declared ||
      o.approvalAgent != i.agent || o.approvalSession != i.session || o.approvalCall != i.callId then
    return some "approval identity"
  if o.started != i.callId || o.asked != i.callId || o.resultId != i.callId ||
      o.requestId.raw.isEmpty || o.requestId != o.decisionId || o.sources != [o.startSeq] ||
      !(o.startSeq < o.askSeq && o.askSeq < o.decisionSeq && o.decisionSeq < o.endSeq) ||
      o.failed == grant then return some "journal binding"
  let stages := if grant then ["policy","guard","wrapper","body","post","result"] else ["policy","post","result"]
  if o.visits.map (·.stage) != stages then return some "dispatch count or stage order"
  if !stageBinding o.visits i grant then return some "runtime identity"
  if o.visits.any (fun v => v.locked.length != 3) then return some "missing field evidence"
  if o.terminalWritesRejected != [true,true,true] then return some "terminal write"
  match mode with
  | "binding" => return none
  | "immutable" =>
    if o.visits.any (fun v => v.locked != [true,true,true]) then return some "runtime fields not all locked"
    return none
  | _ => return some "unknown property"

namespace Attribution

inductive Verdict where
  | same | different | insufficient
  deriving DecidableEq, Repr

/-- Missing evidence never equals an observed value. Two conflicting observations
    suffice to disprove equality even if the third source is unavailable. -/
def compareThree [DecidableEq α] (approved executed recorded : Option α) : Verdict :=
  match [approved, executed, recorded].reduceOption with
  | [] => .insufficient
  | x :: xs =>
    if xs.any (fun y => decide (x ≠ y)) then .different
    else if xs.length = 2 then .same else .insufficient

/-- A persisted approval decision and result must first be attributable to this
    request and start. After joining, compare only independently visible fields. -/
def directEvidence (field : String) (o : HookIdentityTrace) : Option String := Id.run do
  if o.outcome != "allowed-once" then return some "no approved execution"
  if o.requestId.raw.isEmpty || o.requestId != o.decisionId || o.sources != [o.startSeq] ||
      !(o.startSeq < o.askSeq && o.askSeq < o.decisionSeq && o.decisionSeq < o.endSeq) then
    return some "unjoined journal"
  let [body] := o.visits.filter (fun v => v.stage == "body") | return some "no unique body"
  if o.session != o.approvalSession || o.session != body.identity.session then
    return some "different session"
  let v : Verdict := match field with
    | "callId" =>
        if o.declared != o.started || o.asked != o.approvalCall || o.started != o.resultId then .different
        else compareThree (some o.approvalCall) (some body.identity.callId) (some o.resultId)
    | "agent" => compareThree (some o.approvalAgent) (some body.identity.agent) none
    | "toolSet" => compareThree none (some body.identity.toolSet) none
    | _ => .insufficient
  match v with
  | .same => return none
  | .different => return some "direct evidence differs"
  | .insufficient => return some "insufficient direct evidence"

namespace Native

/-- Source correspondence for one approved Native root call that reached a
    unique body and persisted its result. The body is observed independently:
    none of its identity fields is constrained to equal the step snapshot. -/
structure Settled (step : Identity) (t : HookIdentityTrace) (body : HookVisit) : Prop where
  approval : t.outcome = "allowed-once"
  askId : t.requestId.raw.isEmpty = false
  decision : t.requestId = t.decisionId
  source : t.sources = [t.startSeq]
  order : t.startSeq < t.askSeq ∧ t.askSeq < t.decisionSeq ∧ t.decisionSeq < t.endSeq
  uniqueBody : t.visits.filter (fun v => v.stage == "body") = [body]
  declared : t.declared = step.callId
  started : t.started = step.callId
  resultId : t.resultId = step.callId
  asked : t.asked = t.approvalCall
  approvalCall : t.approvalCall = step.callId
  approvalAgent : t.approvalAgent = step.agent
  approvalSession : t.approvalSession = step.session
  journalSession : t.session = step.session

inductive Field where
  | callId | agent | toolSet

def Field.key : Field → String
  | .callId => "callId"
  | .agent => "agent"
  | .toolSet => "toolSet"

end Native

end Attribution

structure Probe where
  id : Model.ToolCallId
  session : Model.SessionId
  granted : Bool
  deriving FromJson

/-- Immutable policy identity. The read-only observer projects stage, request
    key and whether the policy decision authorizes entering this body. -/
def unchangedStages (p : Probe) : List (String × (Model.SessionId × Model.ToolCallId)) :=
  let i : Identity := ⟨p.session,p.id,1,1⟩
  let stages := ["policy"] ++ (if authorized p.granted i i then ["guard","wrapper","body"] else []) ++ ["post","result"]
  stages.map fun stage => (stage,auditKey i)

end Unit37
