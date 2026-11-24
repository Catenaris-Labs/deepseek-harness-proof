import Unit26.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit26

attribute [local simp] Model.rootId

theorem child_lineage (p : LineageIdentity) (id : Model.ToolCallId) (name : String) (t : Nat) :
    (child p id name t).parent = some p.token ∧
    (child p id name t).rootCallId = p.rootCallId ∧
    (child p id name t).agent = p.agent ∧ (child p id name t).session = p.session ∧
    (child p id name t).toolSet = p.toolSet := by simp [child]

theorem distinct_siblings (p : LineageIdentity) {a b : Model.ToolCallId} (na nb : String)
    (ta tb : Nat) (h : a ≠ b) : child p a na ta ≠ child p b nb tb :=
  fun eq => h (congrArg (fun (i : LineageIdentity) => i.callId) eq)

theorem observed_identity (i : LineageIdentity) (allowed probe : Bool) {v : LineageVisit}
    (h : v ∈ trace i allowed probe) : v.identity = i := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  rfl

theorem denied_has_no_body (i : LineageIdentity) (probe : Bool) (v : LineageVisit)
    (h : v ∈ trace i false probe) : v.stage ≠ .body := by
  simp [trace, stages] at h
  rcases h with h | h | h <;> subst v <;> intro contra <;> cases contra

theorem child_audit (p : LineageIdentity) (id : Model.ToolCallId) (name : String) (t : Nat) :
    key (child p id name t) (some p.callId) =
      ⟨p.session, id, some p.rootCallId, some p.callId⟩ := rfl

theorem accepted_row_binds_execution_and_audit (r : Row) (i : LineageIdentity)
    (p : Option Model.ToolCallId) (allowed probe : Bool) (h : checkRow r i p allowed probe = true) :
    (∀ v ∈ r.visits, v.identity = i) ∧ r.started = key i p ∧ r.settled = key i p := by
  simp only [checkRow, decide_eq_true_eq] at h
  exact ⟨fun _ hv => observed_identity i allowed probe (h.1 ▸ hv), h.2.1, h.2.2.1.trans h.2.1⟩

theorem planned_visit_and_result_share_owner (i : LineageIdentity) (p : Option Model.ToolCallId) (allow probe : Bool)
    (v : LineageVisit) (visited : v ∈ (expectedRow i p allow probe).visits) :
    key v.identity p = (expectedRow i p allow probe).settled := by
  rw [observed_identity i allow probe visited]
  rfl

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
