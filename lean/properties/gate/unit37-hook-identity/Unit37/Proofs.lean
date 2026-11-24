import Unit37.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit37

attribute [local simp] Model.boundTo

theorem approved_original (i : Identity) : authorized true i i = true := by simp [authorized]

theorem denied_has_no_body (a b : Identity) : authorized false a b = false := rfl

theorem changed_callId (i : Identity) (v : Model.ToolCallId) (h : v ≠ i.callId) :
    authorized true i (applyEdit i (.callId v)) = false := by
  have different : i ≠ applyEdit i (.callId v) := fun same => h (congrArg Model.ToolExecutionIdentity.callId same).symm
  simp [authorized, different]

theorem changed_agent (i : Identity) (v : Nat) (h : v ≠ i.agent) :
    authorized true i (applyEdit i (.agent v)) = false := by
  have different : i ≠ applyEdit i (.agent v) := fun same => h (congrArg Model.ToolExecutionIdentity.agent same).symm
  simp [authorized, different]

theorem changed_toolSet (i : Identity) (v : Nat) (h : v ≠ i.toolSet) :
    authorized true i (applyEdit i (.toolSet v)) = false := by
  have different : i ≠ applyEdit i (.toolSet v) := fun same => h (congrArg Model.ToolExecutionIdentity.toolSet same).symm
  simp [authorized, different]

theorem toolSet_change_invisible_in_audit (i : Identity) (v : Nat) (h : v ≠ i.toolSet) :
    auditKey i = auditKey (applyEdit i (.toolSet v)) ∧
    authorized true i (applyEdit i (.toolSet v)) = false :=
  ⟨rfl, changed_toolSet i v h⟩

/-- If two distinct bodies have the same recorded key, no decision function of
    those keys can recover approval-to-body equality for all inputs. -/
theorem no_key_only_decider (key : Identity → κ) (a b : Identity)
    (collision : key a = key b) (different : a ≠ b) :
    ¬ ∃ decideFromLog : κ → κ → Bool, ∀ x y,
      decideFromLog (key x) (key y) = authorized true x y := by
  rintro ⟨f, correct⟩
  have good := correct a a
  have bad := correct a b
  rw [← collision] at bad
  simp [authorized] at good
  simp [authorized, different, good] at bad

theorem journal_cannot_decide_binding (i : Identity) :
    ¬ ∃ f : (Model.SessionId × Model.ToolCallId) → (Model.SessionId × Model.ToolCallId) → Bool, ∀ x y,
      f (auditKey x) (auditKey y) = authorized true x y := by
  apply no_key_only_decider auditKey i { i with agent := i.agent + 1 } rfl
  intro same
  have h := congrArg Model.ToolExecutionIdentity.agent same
  simp at h

theorem checked_body_matches_grant (visits : List HookVisit) (i : Identity) (grant : Bool) (v : HookVisit)
    (valid : stageBinding visits i grant = true) (seen : v ∈ visits) (body : v.stage = "body") :
    grant = true ∧ v.identity = i := by
  have validVisit := List.all_eq_true.mp valid v seen
  simp [body, authorized] at validVisit
  exact ⟨validVisit.2.1, validVisit.1⟩

namespace Attribution

theorem same_requires_three [DecidableEq α] (a b c : Option α) :
    compareThree a b c = .same ↔ ∃ x, a = some x ∧ b = some x ∧ c = some x := by
  cases a <;> cases b <;> cases c <;> simp [compareThree, List.reduceOption, List.filterMap, List.any_cons] <;> grind

def conflict [DecidableEq α] (a b : Option α) : Prop :=
  ∃ x y, a = some x ∧ b = some y ∧ x ≠ y

theorem different_iff_conflict [DecidableEq α] (a b c : Option α) :
    compareThree a b c = .different ↔ conflict a b ∨ conflict a c ∨ conflict b c := by
  cases a <;> cases b <;> cases c <;>
    simp [conflict, compareThree, List.reduceOption, List.filterMap, List.any_cons] <;> grind

#guard compareThree (some "a") (some "b") none == .different

#guard compareThree (some "a") none (some "b") == .different

#guard compareThree (none : Option Nat) none none == .insufficient

namespace Native

/-- The source equations admit a trace for every pair of snapshots in the
    abstraction. This is a consistency witness, not Host reachability. -/
theorem model_has_settled_trace (s actual : Identity) :
    ∃ t b, Settled s t b ∧ b.identity = actual := by
  let b : HookVisit := ⟨⟨"body", actual⟩, []⟩
  let t : HookIdentityTrace := {
    session := s.session, declared := s.callId, started := s.callId, asked := s.callId,
    requestId := ⟨"request"⟩, decisionId := ⟨"request"⟩, outcome := "allowed-once", resultId := s.callId,
    startSeq := 1, askSeq := 2, decisionSeq := 3, endSeq := 4, sources := [1], failed := false,
    approvalAgent := s.agent, approvalCall := s.callId, approvalSession := s.session,
    visits := [b], terminalWritesRejected := [] }
  refine ⟨t, b, ?_, rfl⟩
  constructor <;> try rfl
  change (1 : Nat) < 2 ∧ 2 < 3 ∧ 3 < 4
  decide

private theorem evidence_eq {s : Identity} {t : HookIdentityTrace} {b : HookVisit} (h : Settled s t b)
    (field : Field) :
    directEvidence field.key t =
      (if s.session ≠ b.identity.session then some "different session" else
        let v := match field with
          | .callId => compareThree (some s.callId) (some b.identity.callId) (some s.callId)
          | .agent => compareThree (some s.agent) (some b.identity.agent) none
          | .toolSet => Verdict.insufficient
        match v with
        | .same => none
        | .different => some "direct evidence differs"
        | .insufficient => some "insufficient direct evidence") := by
  cases field <;> by_cases session : s.session = b.identity.session <;>
    simp [Field.key, directEvidence, h.approval, h.askId, ← h.decision, h.source, h.order.1,
      h.order.2.1, h.order.2.2, h.uniqueBody, h.journalSession, h.approvalSession, h.declared,
      h.started, h.resultId, h.asked, h.approvalCall, h.approvalAgent, session, compareThree,
      List.reduceOption, List.filterMap]
  -- The statement's match and the model's are separate matchers; split on their shared test.
  all_goals (repeat' split) <;> simp_all

/-- Changing only the call label disagrees with the live approval and with the
    stored result label, even when both durable event links are correct. -/
theorem callId_changed_after_approval {s : Identity} {t : HookIdentityTrace} {b : HookVisit}
    (h : Settled s t b) (session : s.session = b.identity.session)
    (changed : b.identity.callId ≠ s.callId) :
    t.approvalCall = t.resultId ∧ b.identity.callId ≠ t.resultId ∧
    directEvidence "callId" t = some "direct evidence differs" := by
  refine ⟨h.approvalCall.trans h.resultId.symm, h.resultId ▸ changed, ?_⟩
  have observe := evidence_eq h .callId
  simp only [Field.key] at observe
  rw [observe]
  simp [session, compareThree, List.reduceOption, List.filterMap, Ne.symm changed]

/-- Distinct agent references disagree even when both agents name the same
    session. A changed session is reported separately by the same judge. -/
theorem agent_changed_after_approval {s : Identity} {t : HookIdentityTrace} {b : HookVisit}
    (h : Settled s t b) (changed : b.identity.agent ≠ s.agent) :
    t.session = t.approvalSession ∧ b.identity.agent ≠ t.approvalAgent ∧
    directEvidence "agent" t =
      some (if s.session = b.identity.session then "direct evidence differs" else "different session") := by
  refine ⟨h.journalSession.trans h.approvalSession.symm, h.approvalAgent ▸ changed, ?_⟩
  have observe := evidence_eq h .agent
  simp only [Field.key] at observe
  rw [observe]
  by_cases same : s.session = b.identity.session <;>
    simp [same, compareThree, List.reduceOption, List.filterMap, Ne.symm changed]

/-- The full step-to-body binding can fail while the three-source evidence for
    the tool-set reference remains insufficient. -/
theorem toolSet_changed_after_approval {s : Identity} {t : HookIdentityTrace} {b : HookVisit}
    (h : Settled s t b) (session : s.session = b.identity.session)
    (changed : b.identity.toolSet ≠ s.toolSet) :
    authorized true s b.identity = false ∧
    directEvidence "toolSet" t = some "insufficient direct evidence" := by
  have distinct : s ≠ b.identity := fun eq => changed (congrArg Model.ToolExecutionIdentity.toolSet eq).symm
  refine ⟨by simp [authorized, distinct], ?_⟩
  simpa [Field.key, session] using evidence_eq h .toolSet

end Native

end Attribution

def sessionIdentity (k : Model.CardOccurrence) (approved : Identity) (grant : Bool) : Smh.Refinement
    (Model.inFlightProtocol k {} (fun actual => .bodyIdentity actual none actual.callId))
    (Model.currentValue (none : Option Bool)) where
  state s := (s.val.surfaces k).identity.map (fun x => authorized grant approved x.1)
  event actual := some (some (authorized grant approved actual))
  init := rfl
  step s e := by simp [Model.inFlightProtocol,s.property,Model.sessionStep,Model.surfaceStep,Model.putAt,Model.currentValue]

theorem sessionIdentityMixed (k : Model.CardOccurrence) (approved : Identity) (grant : Bool) :
    (Model.surfaceSlice k).Tracks (Model.whenLive k (sessionIdentity k approved grant).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

private def sessionIdentityDecoder (k : Model.CardOccurrence) (approved : Identity) (grant : Bool) : Model.LiveDecoderFor (sessionIdentity k approved grant) where
  read
    | .signal j (.bodyIdentity v none root) => if j = k ∧ root = v.callId then some v else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; simp

def sessionIdentityExecution (k : Model.CardOccurrence) (approved : Identity) (grant : Bool) : Smh.Refinement Model.sessionMachine
    (Model.liveExecution k (Model.surfaceSlice k) (sessionIdentity k approved grant) (sessionIdentityDecoder k approved grant)) :=
  Model.liveExecutionProjection k (Model.surfaceSlice k) (sessionIdentity k approved grant) (sessionIdentityMixed k approved grant) (sessionIdentityDecoder k approved grant)

theorem sessionIdentityInHost (k : Model.CardOccurrence) (approved : Identity) (grant : Bool) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionIdentityExecution k approved grant)) :=
  Model.replayInHost _

end Unit37
