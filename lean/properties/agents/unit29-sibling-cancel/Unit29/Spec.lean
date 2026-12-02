import Unit29.Proofs

/-! The rules of `spec/agents/unit29-sibling-cancel.md` as theorems about the model.

`requestStop` cancels one child call, `finish` releases one body with its value, and
`notice` is the completion notice. The original `2e39e70` and the fork `254a15c` agree on
this unit: its comparison shows no difference and no judge rejection on either. -/

open Lean

namespace Unit29.Spec

/-- K1: a stop only addresses the chosen child; the sibling completes with its own value. -/
theorem k1_scoped (s : Children) (a b : Model.InvocationKey) (h : a.sessionId ≠ b.sessionId) :
    requestStop s a b = s b :=
  stop_is_scoped (s := s) (a := a) (b := b) (h := h)

theorem k1_sibling (s : Children) (a b : Model.InvocationKey) (late ok : String)
    (h : a.sessionId ≠ b.sessionId) (hb : s b = .running) :
    finish (finish (requestStop s a) a late) b ok b = .completed ok :=
  sibling_completes_with_own_value (s := s) (a := a) (b := b) (late := late) (ok := ok) (h := h) (hb := hb)


/-- K2: a started body drains and is recorded as aborted, even if it returned a value. -/
theorem k2_aborted (s : Children) (a : Model.InvocationKey) (v : String) (h : s a = .running) :
    finish (requestStop s a) a v a = .aborted :=
  late_value_is_discarded (s := s) (a := a) (v := v) (h := h)

theorem k2_notice (s : Children) (k : Model.InvocationKey) (v : String) (h : s k = .running) :
    notice k (finish (requestStop s k) k v k) = some ⟨k.sessionId, "aborted", []⟩ :=
  late_value_absent_from_notice (s := s) (k := k) (v := v) (h := h)

theorem k2_approval (s : Model.SystemState α) (k : Model.InvocationKey)
    (pending : s.decisions k = none) (running : s.children k = .running)
    (events : List Model.SystemEvent) :
    let stopped := (Model.system s).step s (.stop k)
    let final := (Model.system stopped).run events
    final.decisions k = some .cancelled ∧
      (notice k (final.children k) = none ∨
       notice k (final.children k) = some ⟨k.sessionId, "aborted", []⟩) :=
  cancelled_approval_has_no_success_notice (s := s) (k := k) (pending := pending) (running := running) (events := events)


/-- K3: with a shared call ID, each result belongs to its own Session, in either order. -/
theorem k3_owned (a b : Model.InvocationKey) (late ok : String)
    (h : a.sessionId ≠ b.sessionId) (lateFirst : Bool) :
    let pending := requestStop (fun _ => .running) a
    let finalState := if lateFirst then finish (finish pending a late) b ok else finish (finish pending b ok) a late
    notice a (finalState a) = some ⟨a.sessionId, "aborted", []⟩ ∧
      notice b (finalState b) = some ⟨b.sessionId, "completed", [ok]⟩ :=
  both_schedules_report_only_sibling_value (a := a) (b := b) (late := late) (ok := ok) (h := h) (lateFirst := lateFirst)

theorem k3_commute (s : Children) (a b : Model.InvocationKey) (va vb : String) (h : a ≠ b) :
    finish (finish s a va) b vb = finish (finish s b vb) a va :=
  finishes_commute (s := s) (a := a) (b := b) (va := va) (vb := vb) (h := h)


end Unit29.Spec
