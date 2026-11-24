import Model
import Lean.Data.Json


/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Unit26

attribute [local simp] Model.rootId

/-- Reference numbers represent JavaScript reference equality within one turn. -/
structure LineageIdentity extends Model.ToolExecutionIdentity where
  rootCallId : Model.ToolCallId
  token : Nat
  parent : Option Nat
  name : Model.ToolName
  deriving DecidableEq, FromJson, ToJson

def child (p : LineageIdentity) (id : Model.ToolCallId) (name : String) (token : Nat) : LineageIdentity :=
  { p with callId := id, name, token, parent := some p.token }

inductive VisitStage | policy | guard | wrapper | body | result
  deriving DecidableEq, FromJson, ToJson

abbrev LineageVisit := Model.ToolVisit VisitStage LineageIdentity

/-- The transport body is observed indirectly through its child dispatches. -/
def stages (allowed probeBody : Bool) : List VisitStage :=
  [.policy, .guard] ++ (if allowed then [.wrapper] ++ (if probeBody then [.body] else []) else []) ++ [.result]

def trace (i : LineageIdentity) (allowed probeBody : Bool) : List LineageVisit :=
  (stages allowed probeBody).map (fun s => ⟨s, i⟩)

/-- Persisted start/result keys. Only PTC child events store explicit lineage. -/
structure LineageKey where
  session : Model.SessionId
  callId : Model.ToolCallId
  root : Option Model.ToolCallId
  parent : Option Model.ToolCallId
  deriving DecidableEq, FromJson, ToJson

def key (i : LineageIdentity) (parentId : Option Model.ToolCallId) : LineageKey :=
  ⟨i.session, i.callId, parentId.map (fun _ => i.rootCallId), parentId⟩

structure Row where
  visits : List LineageVisit
  started : LineageKey
  settled : LineageKey
  failed : Model.ToolResultFailed
  deriving FromJson, ToJson

inductive DispatchMode | native | ptc deriving FromJson

structure CallIdentityOutput where
  session : Model.SessionId
  rows : List Row
  deriving FromJson

def checkRow (r : Row) (i : LineageIdentity) (parentId : Option Model.ToolCallId) (allowed probe : Bool) : Bool :=
  decide (r.visits = trace i allowed probe ∧ r.started = key i parentId ∧
    r.settled = r.started ∧ r.failed = !allowed)

def root (ref : LineageIdentity) (session : Model.SessionId) (id : Model.ToolCallId) (name : String) (token : Nat) : LineageIdentity :=
  ⟨⟨session, id, ref.agent, ref.toolSet⟩, Model.rootId id none, token, none, name⟩

/-- References are opaque. The wire projection numbers distinct agents, tool
    sets and tokens by first encounter (parents share the token namespace). -/
def expectedRow (i : LineageIdentity) (parent : Option Model.ToolCallId) (allow probe : Bool) : Row :=
  ⟨trace i allow probe, key i parent, key i parent, !allow⟩

def callPlan (mode : DispatchMode) : List Row :=
  let ref : LineageIdentity := ⟨⟨⟨"submitted"⟩, ⟨""⟩, 1, 1⟩, ⟨""⟩, 0, none, ""⟩
  match mode with
  | .native => [
      expectedRow (root ref ref.session ⟨"unit26-a"⟩ "probe_allowed" 1) none true true,
      expectedRow (root ref ref.session ⟨"unit26-b"⟩ "probe_denied" 2) none false true]
  | .ptc =>
    let parent := root ref ref.session ⟨"unit26-root"⟩ "run_code" 1
    [expectedRow parent none true false,
     expectedRow (child parent (Model.childId parent.callId 1) "probe_allowed" 2) (some parent.callId) true true,
     expectedRow (child parent (Model.childId parent.callId 2) "probe_denied" 3) (some parent.callId) false true]

def accepts (mode : DispatchMode) (o : CallIdentityOutput) : Bool := Id.run do
  let some first := o.rows.head? | return false
  let some v := first.visits.head? | return false
  let ref := v.identity
  if ref.agent == 0 || ref.toolSet == 0 || o.session.raw.isEmpty then return false
  let tokens := o.rows.filterMap (fun r => r.visits.head?.map (·.identity.token))
  if tokens.contains 0 || tokens.eraseDups != tokens then return false
  match mode, o.rows, tokens with
  | .native, [a,b], [ta,tb] =>
    return checkRow a (root ref o.session ⟨"unit26-a"⟩ "probe_allowed" ta) none true true &&
      checkRow b (root ref o.session ⟨"unit26-b"⟩ "probe_denied" tb) none false true
  | .ptc, [p,a,b], [tp,ta,tb] =>
    let r := root ref o.session ⟨"unit26-root"⟩ "run_code" tp
    return checkRow p r none true false &&
      checkRow a (child r ⟨"unit26-root:ptc:1"⟩ "probe_allowed" ta) (some r.callId) true true &&
      checkRow b (child r ⟨"unit26-root:ptc:2"⟩ "probe_denied" tb) (some r.callId) false true
  | _, _, _ => return false

def judge (mode : DispatchMode) (o : CallIdentityOutput) : Option String :=
  if accepts mode o then none else some "policy, body, result or durable identity differs from the call tree"

structure Probe where
  id : Model.ToolCallId
  label : Model.SessionId
  allow : Bool
  deriving FromJson

def visitsFor (p : Probe) := trace ⟨⟨p.label,p.id,1,1⟩,p.id,1,none,"probe"⟩ p.allow true

end Unit26
