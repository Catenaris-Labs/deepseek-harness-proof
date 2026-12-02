import Unit12.Proofs

/-! The rules of `spec/gate/unit12-tool-removal.md` as theorems about the model.

`RegistryState` is the Turn, preset and projection service seen by a call; `removeTools`,
`withdrawProjections` and `finishAllowedReview` its transitions. The original `2e39e70`
and the fork `254a15c` agree on this unit: its comparison shows no difference and no judge
rejection on either. -/

open Lean

namespace Unit12.Spec

/-- T1: a removed tool's late allowed review does not run it. -/
theorem t1_removed (s : RegistryState) (active : s.turn = .active) : finishAllowedReview (removeTools s) .bash = .unknownTool :=
  removed_bash_cannot_dispatch s active

/-- T2: removing a tool keeps the Turn, the preset and the projections; the remaining tools
still run. -/
theorem t2_remaining (s : RegistryState) (tool : RegisteredTool) (active : s.turn = .active) (remaining : tool ≠ .bash) :
    ((removeTools s).projectionsAvailable = s.projectionsAvailable ∧ (removeTools s).preset = s.preset ∧
      (removeTools s).turn = s.turn) ∧ finishAllowedReview (removeTools s) tool = .ran :=
  ⟨removal_keeps_review_environment s, remaining_tool_can_dispatch s tool active remaining⟩

/-- T3: withdrawing the projection service disposes the Turn; a late allowed review is
cancelled, and the disposed Turn starts nothing. -/
theorem t3_withdrawn (s : RegistryState) (tool : RegisteredTool) (events : List Change) :
    (withdrawProjections s).turn = .disposed ∧ mayStart (withdrawProjections s) = false ∧
      finishAllowedReview (withdrawProjections s) tool = .cancelled ∧
      mayStart (events.foldl change (withdrawProjections s)) = false :=
  ⟨(projection_withdrawal_closes_turn s).1, (projection_withdrawal_closes_turn s).2,
    late_review_cannot_dispatch_after_withdrawal s tool,
    disposed_turn_stays_closed _ events (projection_withdrawal_closes_turn s).1⟩

/-- T4: removing registrations alone never ends the Turn; only the withdrawal does. -/
theorem t4_distinct (s : RegistryState) (n : Nat) :
    ((List.replicate n Change.removeRegistration).foldl change s).turn = s.turn :=
  registrations_alone_preserve_turn s n

end Unit12.Spec
