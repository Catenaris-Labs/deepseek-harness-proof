import Unit26.Proofs

/-! The rules of `spec/gate/unit26-call-identity.md` as theorems about the model.

`trace i allowed probe` is the stages one call passes; `child` is a nested call's
identity; `key` is the identity its records carry. The original `2e39e70` and the fork
`254a15c` agree on this unit: its comparison shows no difference and no judge rejection on
either. -/

open Lean

namespace Unit26.Spec

/-- I1: every stage sees the call's own identity; a child keeps the root, Agent, Session
and tool set and names its parent's token; siblings are distinct. -/
theorem i1_identity (i : LineageIdentity) (allowed probe : Bool) {v : LineageVisit} (h : v ∈ trace i allowed probe) :
    v.identity = i := observed_identity i allowed probe h

theorem i1_child (p : LineageIdentity) (id : Model.ToolCallId) (name : String) (t : Nat) :
    (child p id name t).parent = some p.token ∧ (child p id name t).rootCallId = p.rootCallId ∧
      (child p id name t).agent = p.agent ∧ (child p id name t).session = p.session ∧ (child p id name t).toolSet = p.toolSet :=
  child_lineage p id name t

theorem i1_siblings (p : LineageIdentity) {a b : Model.ToolCallId} (na nb : String) (ta tb : Nat) (h : a ≠ b) :
    child p a na ta ≠ child p b nb tb := distinct_siblings p na nb ta tb h

/-- I2: a denied call has no body stage. -/
theorem i2_denied (i : LineageIdentity) (probe : Bool) (v : LineageVisit) (h : v ∈ trace i false probe) : v.stage ≠ .body :=
  denied_has_no_body i probe v h

/-- I3: the call and result records carry the call's own key, the one every stage saw. -/
theorem i3_audit (i : LineageIdentity) (p : Option Model.ToolCallId) (allow probe : Bool) (v : LineageVisit)
    (visited : v ∈ (expectedRow i p allow probe).visits) : key v.identity p = (expectedRow i p allow probe).settled :=
  planned_visit_and_result_share_owner i p allow probe v visited

theorem i3_child_key (p : LineageIdentity) (id : Model.ToolCallId) (name : String) (t : Nat) :
    key (child p id name t) (some p.callId) = ⟨p.session, id, some p.rootCallId, some p.callId⟩ := child_audit p id name t

end Unit26.Spec
