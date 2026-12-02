import Unit52.Proofs

/-! The rules of `spec/approval/unit52-ptc-child-consent.md` as theorems about the model.

`step` advances the parent and child approvals of one PTC program; `canWrite` is whether the
child's write may happen. The original `2e39e70` and the fork `254a15c` agree on
this unit: its comparison shows no difference and no judge rejection on either. -/

open Lean

namespace Unit52.Spec

/-- P1: the child needs its own grant; the parent's grant alone does not do. -/
theorem p1_both (c : Consent) :
    canWrite c = true ↔ c.parent = true ∧ c.child = true :=
  both_grants_required (c := c)

theorem p1_parent_alone : canWrite ⟨true, false⟩ = false :=
  parent_grant_alone 

theorem p1_parent_refused (child : Bool) : canWrite ⟨false, child⟩ = false :=
  parent_refusal (child := child)

theorem p1_not_banked :
    [.childReply true, .parentReply true, .write].foldl step .parentPending = .childPending :=
  early_child_grant_is_not_banked 


/-- P2, P3: a denial is final; later replies change nothing. -/
theorem p2_denial (events : List ConsentEvent) :
    events.foldl step .denied = .denied :=
  denial_absorbs_arbitrary_suffix (events := events)


/-- P4: the write happens only after both grants, in order. -/
theorem p4_write (p c : Bool) :
    ([.parentReply p, .childReply c, .write].foldl step .parentPending = .written) ↔
      p = true ∧ c = true :=
  write_requires_ordered_consent (p := p) (c := c)


end Unit52.Spec
