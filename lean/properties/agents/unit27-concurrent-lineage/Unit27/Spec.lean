import Unit27.Proofs

/-! The rules of `spec/agents/unit27-concurrent-lineage.md` as theorems about the model.

`inbox` is the results a Session receives; `chain` and `tree` the nested calls of one
path; `laneMatches` and `valid` the accepted observation of two concurrent Sessions. The
original `2e39e70` and the fork `254a15c` agree on this unit: its comparison shows no
difference and no judge rejection on either. -/

open Lean

namespace Unit27.Spec

/-- P1: a Session never receives another Session's result, whatever the completion order,
even with a shared root call ID. -/
theorem p1_isolated (sid : Model.SessionId) (e : Delivery) (h : e.session ≠ sid) (before after : List Delivery) :
    inbox sid (before ++ e :: after) = inbox sid (before ++ after) := other_session_invisible sid e h before after

theorem p1_shared_id (m : CompositionMode) (o : ConcurrentCallObservation) (h : valid m o = true) :
    o.a.disk.callId = o.b.disk.callId ∧ inbox o.a.session [o.b.disk, o.a.disk] = [o.a.model] ∧
      inbox o.b.session [o.b.disk, o.a.disk] = [o.b.model] := accepted_run_separates_shared_id_results m o h

/-- P2: every nested call names its immediate parent, and the whole chain keeps the root. -/
theorem p2_lineage (p : Node) (n : Nat) (name : String) (path : List (Nat × String)) :
    (descend p n name).parent = some p.callId ∧ (∀ x ∈ chain p path, x.root = p.root) ∧ linked p (chain p path) ∧
      (chain p path).length = path.length :=
  ⟨each_edge_has_immediate_parent p n name, all_descendants_keep_root p path, chain_links_every_level p path,
    configured_chain_depth p path⟩

/-- P3: the two Sessions' Agents and tool sets differ. -/
theorem p3_scope (m : CompositionMode) (o : ConcurrentCallObservation) (h : valid m o = true) :
    o.a.agent ≠ o.b.agent ∧ o.a.toolSet ≠ o.b.toolSet := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨_, ag, ts, _⟩, _⟩, _⟩ := h
  exact ⟨ag, ts⟩

/-- P4: nested calls finish in the reverse of their start order, and each lane delivers its
own result. -/
theorem p4_leaf_to_root (m : CompositionMode) (l : Lane) (v : String) (h : laneMatches m l v = true) :
    l.starts = tree m ∧ l.finishes = (tree m).reverse ∧ l.disk = ⟨l.session, ⟨rootId⟩, v⟩ := by
  refine ⟨?_, ?_, (accepted_lane_delivers_own_result m l v h).1⟩ <;> simp [laneMatches] at h
  · exact h.1
  · exact h.2.1

/-- P5: the second Session enters and completes while the first waits. -/
theorem p5_overlap (m : CompositionMode) (o : ConcurrentCallObservation) (h : valid m o = true) :
    o.entered = [o.a.session, o.b.session] ∧ o.completed = [o.b.session, o.a.session] := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨_, _, _, _, _, _, _, en, co⟩, _⟩, _⟩ := h
  exact ⟨en, co⟩

end Unit27.Spec
