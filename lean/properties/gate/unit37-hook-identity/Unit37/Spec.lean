import Unit37.Proofs

/-! The rules of `spec/gate/unit37-hook-identity.md` as theorems about the model.

The stages a call passes are `unchangedStages`; a body is entered only when `authorized`.
The original `2e39e70` and the fork `254a15c` agree here: both lock the call ID, Agent and
tool set, and the unit's comparisons show no difference and no judge rejection on either.
The name and argument rewrites of issue 5 are unit 4's rules. -/

open Lean

namespace Unit37.Spec

/-- H1: every stage and every audit record sees the policy's Session and call ID; a body
that passes the stage check runs under the granted identity. -/
theorem h1_same_identity (p : Probe) : ∀ x ∈ unchangedStages p, x.2 = (p.session, p.id) := by
  intro x mem
  simp only [unchangedStages, List.mem_map] at mem
  obtain ⟨_, _, rfl⟩ := mem
  rfl

theorem h1_body (visits : List HookVisit) (i : Identity) (grant : Bool) (v : HookVisit)
    (valid : stageBinding visits i grant = true) (seen : v ∈ visits) (body : v.stage = "body") :
    grant = true ∧ v.identity = i :=
  checked_body_matches_grant visits i grant v valid seen body

/-- H2: a refused call skips guard, wrapper and body; post-processing and the result run. -/
theorem h2_stages (p : Probe) :
    (unchangedStages p).map Prod.fst = if p.granted then ["policy", "guard", "wrapper", "body", "post", "result"]
      else ["policy", "post", "result"] := by
  cases h : p.granted <;> simp [unchangedStages, authorized, Model.boundTo, h]

theorem h2_denied (a b : Identity) : authorized false a b = false := denied_has_no_body a b

/-- H3: an approval covers only the identity it was given; a changed call ID, Agent or tool
set is not authorized, and the journal key alone cannot tell. -/
theorem h3_identity (i : Identity) (c : Model.ToolCallId) (a t : Nat)
    (hc : c ≠ i.callId) (ha : a ≠ i.agent) (ht : t ≠ i.toolSet) :
    authorized true i i = true ∧ authorized true i (applyEdit i (.callId c)) = false ∧
      authorized true i (applyEdit i (.agent a)) = false ∧ authorized true i (applyEdit i (.toolSet t)) = false :=
  ⟨approved_original i, changed_callId i c hc, changed_agent i a ha, changed_toolSet i t ht⟩

theorem h3_journal (i : Identity) :
    ¬ ∃ f : (Model.SessionId × Model.ToolCallId) → (Model.SessionId × Model.ToolCallId) → Bool, ∀ x y,
      f (auditKey x) (auditKey y) = authorized true x y := journal_cannot_decide_binding i

end Unit37.Spec
