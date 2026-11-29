import Model.JobAudit

namespace Model.JobAudit

private theorem pending_after_settlements (ids pending : List JobId) (j : JobId) :
    j ∈ (ids.map Event.settle).foldl step pending ↔ j ∈ pending ∧ j ∉ ids := by
  induction ids generalizing pending with
  | nil => simp
  | cons id ids ih =>
    simp [step, ih, and_assoc]

/-- On every finite owned journal a completed writable cold open leaves no orphan.
    A partial repair is itself another finite journal, so the theorem applies there too. -/
theorem cold_open_settles_all (events : List Event) :
    (events ++ closers events).foldl step [] = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro j
  simp [List.foldl_append, closers, pending_after_settlements]

theorem second_open_adds_no_settlements (events : List Event) :
    closers (events ++ closers events) = [] := by
  exact congrArg (List.map Event.settle) (cold_open_settles_all events)

/-- Regression frame for the job audit fix (#9): recovery adds settlements only, one for each
    registration still pending, and nothing on a journal without one. -/
theorem closers_only_settle_pending (events : List Event) :
    (∀ e ∈ closers events, ∃ id ∈ events.foldl step [], e = .settle id) ∧
    (closers events = [] ↔ events.foldl step [] = []) := by
  constructor
  · intro e he
    simp only [closers, List.mem_map] at he
    obtain ⟨id, hid, rfl⟩ := he
    exact ⟨id, hid, rfl⟩
  · simp [closers]

end Model.JobAudit
