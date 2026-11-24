import Model
import Lean.Data.Json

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

theorem child_lineage (p : LineageIdentity) (id : Model.ToolCallId) (name : String) (t : Nat) :
    (child p id name t).parent = some p.token ∧
    (child p id name t).rootCallId = p.rootCallId ∧
    (child p id name t).agent = p.agent ∧ (child p id name t).session = p.session ∧
    (child p id name t).toolSet = p.toolSet := by simp [child]

theorem distinct_siblings (p : LineageIdentity) {a b : Model.ToolCallId} (na nb : String)
    (ta tb : Nat) (h : a ≠ b) : child p a na ta ≠ child p b nb tb :=
  fun eq => h (congrArg (fun (i : LineageIdentity) => i.callId) eq)

inductive VisitStage | policy | guard | wrapper | body | result
  deriving DecidableEq, FromJson, ToJson

abbrev LineageVisit := Model.ToolVisit VisitStage LineageIdentity

/-- The transport body is observed indirectly through its child dispatches. -/
def stages (allowed probeBody : Bool) : List VisitStage :=
  [.policy, .guard] ++ (if allowed then [.wrapper] ++ (if probeBody then [.body] else []) else []) ++ [.result]

def trace (i : LineageIdentity) (allowed probeBody : Bool) : List LineageVisit :=
  (stages allowed probeBody).map (fun s => ⟨s, i⟩)

theorem observed_identity (i : LineageIdentity) (allowed probe : Bool) {v : LineageVisit}
    (h : v ∈ trace i allowed probe) : v.identity = i := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  rfl

theorem denied_has_no_body (i : LineageIdentity) (probe : Bool) (v : LineageVisit)
    (h : v ∈ trace i false probe) : v.stage ≠ .body := by
  simp [trace, stages] at h
  rcases h with h | h | h <;> subst v <;> intro contra <;> cases contra

/-- Persisted start/result keys. Only PTC child events store explicit lineage. -/
structure LineageKey where
  session : Model.SessionId
  callId : Model.ToolCallId
  root : Option Model.ToolCallId
  parent : Option Model.ToolCallId
  deriving DecidableEq, FromJson, ToJson

def key (i : LineageIdentity) (parentId : Option Model.ToolCallId) : LineageKey :=
  ⟨i.session, i.callId, parentId.map (fun _ => i.rootCallId), parentId⟩

theorem child_audit (p : LineageIdentity) (id : Model.ToolCallId) (name : String) (t : Nat) :
    key (child p id name t) (some p.callId) =
      ⟨p.session, id, some p.rootCallId, some p.callId⟩ := rfl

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

theorem accepted_row_binds_execution_and_audit (r : Row) (i : LineageIdentity)
    (p : Option Model.ToolCallId) (allowed probe : Bool) (h : checkRow r i p allowed probe = true) :
    (∀ v ∈ r.visits, v.identity = i) ∧ r.started = key i p ∧ r.settled = key i p := by
  simp only [checkRow, decide_eq_true_eq] at h
  exact ⟨fun _ hv => observed_identity i allowed probe (h.1 ▸ hv), h.2.1, h.2.2.1.trans h.2.1⟩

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

theorem planned_visit_and_result_share_owner (i : LineageIdentity) (p : Option Model.ToolCallId) (allow probe : Bool)
    (v : LineageVisit) (visited : v ∈ (expectedRow i p allow probe).visits) :
    key v.identity p = (expectedRow i p allow probe).settled := by
  rw [observed_identity i allow probe visited]
  rfl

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

def nestedTokenRefinement (initial : LineageIdentity) : Smh.Refinement
    (⟨initial,fun p (e : Model.ToolCallId × String × Nat) => child p e.1 e.2.1 e.2.2⟩ : Smh.Machine LineageIdentity _)
    (Model.tokenLineage (initial.rootCallId,initial.parent,initial.token)) where
  state p := (p.rootCallId,p.parent,p.token)
  event e := some e.2.2
  init := rfl
  step _ _ := rfl

theorem session_body_retains_root (s : Model.SessionState) (k : Model.CardOccurrence)
    (body : LineageIdentity) (live : Model.liveOccurrence s k = true) :
    ((Model.sessionStep s (.signal k (.bodyIdentity body.toToolExecutionIdentity body.parent body.rootCallId))).surfaces k).identity =
      some (body.toToolExecutionIdentity,body.parent,body.rootCallId) := by
  simp [Model.sessionStep,Model.surfaceStep,Model.putAt,live]

def sessionTrace (k : Model.CardOccurrence) (initial : LineageIdentity) : Smh.Refinement Model.observedSession
    (Model.tokenLineage (initial.rootCallId,initial.parent,initial.token)) :=
  Model.observeUnit (nestedTokenRefinement initial) (Model.onSurface k fun
    | .ptcEnter id name token => some (id,name,token)
    | _ => none)

def sessionParents (k : Model.CardOccurrence) (id root : Model.ToolCallId) (name : String) (parent : Option Nat) (token : Nat) : Smh.Refinement
    (Model.inFlightProtocol k {} (fun next => .ptcEnter id name next))
    (Model.tokenLineage (root,parent,token)) :=
  Model.tokenProjection k id root name parent token

theorem sessionParentsMixed (k : Model.CardOccurrence) (id root : Model.ToolCallId) (name : String) (parent : Option Nat) (token : Nat) :
    (Model.surfaceSlice k).Tracks (Model.whenLive k (sessionParents k id root name parent token).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

private def sessionParentsDecoder (k : Model.CardOccurrence) (id root : Model.ToolCallId) (name : String) (parent : Option Nat) (token : Nat) : Model.LiveDecoderFor (sessionParents k id root name parent token) where
  read
    | .signal j (.ptcEnter c nm v) => if j = k ∧ c = id ∧ nm = name then some v else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; simp

def sessionParentsExecution (k : Model.CardOccurrence) (id root : Model.ToolCallId) (name : String) (parent : Option Nat) (token : Nat) : Smh.Refinement Model.sessionMachine
    (Model.liveExecution k (Model.surfaceSlice k) (sessionParents k id root name parent token) (sessionParentsDecoder k id root name parent token)) :=
  Model.liveExecutionProjection k (Model.surfaceSlice k) (sessionParents k id root name parent token) (sessionParentsMixed k id root name parent token) (sessionParentsDecoder k id root name parent token)

theorem nestedTokenRefinementInHost (initial : LineageIdentity) :
    Model.HostSubstitution (nestedTokenRefinement initial) :=
  Model.substituteInHost _

theorem sessionParentsInHost (k : Model.CardOccurrence) (id root : Model.ToolCallId) (name : String) (parent : Option Nat) (token : Nat) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionParentsExecution k id root name parent token)) :=
  Model.replayInHost _

end Unit26
