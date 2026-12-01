import «GateProgram.types»
import Unit49

namespace DshGate
open Unit1

private def answer (i : GateInput) : String :=
  if i.abort = .approval ∨ i.abort = .pre then "cancelled"
  else match i.approval with
    | some (.decided .allowed) => "allowed-once"
    | some (.decided .rejected) => "rejected"
    | some (.decided .cancelled) => "cancelled"
    | _ => "unavailable"

private def verdict (i : GateInput) :=
  match i.pre with
  | .next | .allow => "allow"
  | .cancel => "cancel"
  | .deny => "deny"
  | .ask => if Pure.approve i.approval.isSome i.hasAgent (answer i) then "allow" else "deny"

/-- A normal scheduled native slot with the callbacks from the Unit1 input.
    Strict lookup may reject a missing tool during preparation. Late lookup
    lets it reach dispatch, where lookup still precedes the tool body. -/
def runs (timing : Model.LookupTiming) (i : GateInput) : Bool :=
  let ready := decide (timing ≠ .strict ∨ i.tool = .echo)
  let cancelledAsk := decide (i.pre = .ask ∧ i.abort = .approval ∧ i.approval.isSome ∧ i.hasAgent)
  Pure.prepareSlot ready (decide (i.abort = .entry)) (verdict i) cancelledAsk i.guards.toArray
      (decide (i.abort = .pre)) &&
    Pure.enterBody (decide (i.wrapper = .next)) (decide (i.abort = .wrapper)) (decide (i.tool = .echo))

private theorem verdict_agrees (i : GateInput) :
    verdict i = "allow" ↔ (decision i).1 = .allow := by
  obtain ⟨tool, pre, approval, agent, guards, abort, wrapper⟩ := i
  cases pre <;> try solve | simp [verdict, decision]
  cases approval with
  | none => simp [verdict, decision, Pure.approve]
  | some reply =>
    cases agent <;> cases abort <;> cases reply with
    | unavailable => simp [verdict, decision, Pure.approve, answer]
    | decided d => cases d <;> simp [verdict, decision, Pure.approve, answer]

private theorem prep (ready entry cancelled late : Bool) (d : String) (gs : List Bool) :
    Pure.prepareSlot ready entry d cancelled gs.toArray late = true ↔
    ready = true ∧ entry = false ∧ cancelled = false ∧ d = "allow" ∧
      gs.any id = false ∧ late = false := by
  cases ready <;> cases entry <;> cases cancelled <;> cases late <;>
    by_cases ha : d = "allow" <;> by_cases hc : d = "cancel" <;>
    simp_all [Pure.prepareSlot]

private theorem no_cancel_at_grant (i : GateInput) (h : verdict i = "allow") :
    ¬(i.pre = .ask ∧ i.abort = .approval ∧ i.approval.isSome ∧ i.hasAgent) := by
  rintro ⟨p,a,_,_⟩
  simp [verdict, p, answer, a, Pure.approve] at h

theorem runs_agree (timing : Model.LookupTiming) (i : GateInput) :
    runs timing i = (semantics timing i).runs := by
  apply Bool.eq_iff_iff.mpr
  rw [runs_iff]
  simp only [runs, Bool.and_eq_true, prep, decide_eq_true_eq, decide_eq_false_iff_not,
    Pure.enterBody]
  constructor
  · rintro ⟨⟨_, entry, _, grant, guards, late⟩, body⟩
    split at body
    · cases body
    · rename_i delegated
      simp at delegated body
      exact ⟨entry, body, (verdict_agrees i).mp grant, guards, delegated.1, late, delegated.2⟩
  · rintro ⟨entry, tool, grant, guards, wrapper, late, abort⟩
    have verdict := (verdict_agrees i).mpr grant
    exact ⟨⟨Or.inr tool, entry, no_cancel_at_grant i verdict, verdict, guards, late⟩,
      by simp [wrapper, abort, tool]⟩

theorem deny_final (v) (i : GateInput) (h : i.pre = .deny) : runs v i = false := by
  rw [runs_agree]; exact deny_is_final v i h

theorem cancel_final (v) (i : GateInput) (h : i.pre = .cancel) : runs v i = false := by
  rw [runs_agree]; exact cancel_is_final v i h

theorem guard_final (v) (i : GateInput) (h : true ∈ i.guards) : runs v i = false := by
  rw [runs_agree]; exact guard_denial_is_final v i h

theorem guard_narrows (v) (i : GateInput) (g : Bool)
    (h : runs v {i with guards := g :: i.guards} = true) : runs v i = true := by
  rw [runs_agree] at h ⊢; exact guards_only_narrow v i g h

theorem permute_guards (v) (i : GateInput) (a b : List Bool) (h : a.Perm b) :
    runs v {i with guards := a} = runs v {i with guards := b} := by
  simpa only [runs_agree] using guard_order_irrelevant v i a b h

theorem ask_granted (v) (i : GateInput) (h : i.pre = .ask) (ran : runs v i = true) :
    i.approval = some (.decided .allowed) ∧ i.hasAgent = true := by
  rw [runs_agree] at ran; exact ask_needs_grant v i h ran

theorem unknown_closed (v) (i : GateInput) (h : i.tool = .ghost) : runs v i = false := by
  rw [runs_agree]; exact unknown_never_runs v i h

/-- Once the normal native slot has asked and has an allow decision, the
    remaining checks govern entry to the tool body. -/
theorem granted_entry (i : GateInput) (asked : (semantics .late i).asked = true)
    (grant : decision i = (.allow, true)) :
    runs .late i = true ↔ i.tool = .echo ∧ i.guards.any id = false ∧
      i.wrapper = .next ∧ i.abort ≠ .wrapper := by
  rw [runs_agree]
  exact Unit49.BodyEntry.granted_entry_iff i asked grant

end DshGate
