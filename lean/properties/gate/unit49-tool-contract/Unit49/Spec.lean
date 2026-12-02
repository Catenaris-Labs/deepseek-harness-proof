import Unit49.Proofs

/-! The rules of `spec/gate/unit49-tool-contract.md` as theorems about the model.

The gate is unit 1's `semantics`, the scoped tool view unit 2's `visible`; `AfterGrant.run`
is the stages after approval and `NativeResolution` a step's tool set. The original `2e39e70` and the fork `254a15c` agree on
this unit: its comparison shows no difference and no judge rejection on either. -/

open Lean

namespace Unit49.Spec

/-- K1: a tool the scope excludes is not listed and never runs. -/
theorem k1_ghost (i : Unit1.GateInput) (h : i.tool = .ghost) :
    (Unit1.semantics .late i).runs = false :=
  ghost_no_body (i := i) (h := h)

theorem k1_scope (s : Unit2.St) (n : Unit2.Nm) (r : Unit2.Reg)
    (a : Unit2.lookup s .A n = some r) (b : Unit2.lookup s .B n = none)
    (denied : Unit2.allAdmit s .A n = false) :
    Unit2.visible .chain s .A n = some r ∧ Unit2.visible .chain s .B n = none :=
  preset_boundary (s := s) (n := n) (r := r) (a := a) (b := b) (denied := denied)


section
open BodyEntry Unit1 AfterGrant

/-- K2: the stages run in order; a refusal or a short-circuiting wrapper stops the rest. -/
theorem k2_entry_iff (i : GateInput) (asked : (semantics .late i).asked = true)
    (grant : decision i = (.allow, true)) :
    (semantics .late i).runs = true ↔
      i.tool = .echo ∧ i.guards.any id = false ∧ i.wrapper = .next ∧ i.abort ≠ .wrapper :=
  BodyEntry.granted_entry_iff (i := i) (asked := asked) (grant := grant)

theorem k2_execute_iff (b : Branches) :
    run b = .execute ↔ b.guardsPass = some true ∧ b.callerLive = some true ∧
      b.schedulerHealthy = some true ∧ b.wrapperForwards = some true ∧
      b.fusedSignalLive = some true ∧ b.registeredToolResolved = some true :=
  AfterGrant.execute_iff (b := b)

theorem k2_wrapper (b : Branches)
    (guards : b.guardsPass = some true) (live : b.callerLive = some true)
    (scheduled : b.schedulerHealthy = some true) (short : b.wrapperForwards = some false) :
    run b = .stopped .aroundDispatch :=
  AfterGrant.wrapper_short_circuit (b := b) (guards := guards) (live := live) (scheduled := scheduled) (short := short)


end

/-- K3: the parent and root identity bind the call; a changed one needs a new binding. -/
theorem k3_same (grant : Bool) (a b : Invocation) :
    bound grant a b = true ↔ grant = true ∧ a = b :=
  binding_requires_same_invocation (grant := grant) (a := a) (b := b)

theorem k3_parent (a b : Invocation) (h : a.parentToken ≠ b.parentToken) :
    bound true a b = false :=
  changed_parent_requires_new_binding (a := a) (b := b) (h := h)

theorem k3_root (a b : Invocation) (h : a.root ≠ b.root) :
    bound true a b = false :=
  changed_root_requires_new_binding (a := a) (b := b) (h := h)


section
open NativeResolution

/-- K4: a step's tool set has one definition per name, entered by name. -/
theorem k4_definition (s : Selection) (definition : Nat) :
    nextAction s = .callTool definition ↔ resolve s = .ok (some definition) :=
  NativeResolution.enters_selected_definition_iff (s := s) (definition := definition)

theorem k4_no_approval (s : Selection) :
    nextAction s ≠ .requestApproval :=
  NativeResolution.resolver_does_not_request_approval (s := s)


end

end Unit49.Spec
