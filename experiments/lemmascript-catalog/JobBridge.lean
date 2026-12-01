import «JobProgram.types»
import Model.Proofs.JobAudit

namespace DshJobs
open Model JobAudit

/-- Per-owner job IDs in JS Map insertion order. Registration payload updates
    are deliberately invisible in this projection. -/
def keys (xs : List JobId) := (xs.map Identifier.raw).toArray

def visit (owner : String) (pending : Array String) : Event → Array String
  | .register id => Pure.jobVisit pending owner "job/registered" owner id.raw
  | .settle id => Pure.jobVisit pending owner "job/settled" owner id.raw

theorem foreign_event (pending : Array String) (owner tag eventOwner id : String)
    (other : eventOwner ≠ owner) : Pure.jobVisit pending owner tag eventOwner id = pending := by
  simp [Pure.jobVisit, other]

private theorem contains_key (xs : List JobId) (id : JobId) :
    (keys xs).contains id.raw = decide (id ∈ xs) := by
  apply Bool.eq_iff_iff.mpr
  simp [keys]
  constructor
  · rintro ⟨x, hx, eq⟩
    cases x; cases id; cases eq; exact hx
  · intro h
    exact ⟨_, h, rfl⟩

private theorem erase_keys (xs : List JobId) (id : JobId) :
    (keys xs).filter (fun k => decide (k ≠ id.raw)) = keys (xs.filter (· != id)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases same : x.raw = id.raw
    · have eq : x = id := by cases x; cases id; cases same; rfl
      subst x
      simpa [keys] using ih
    · have ne : x ≠ id := fun h => same (congrArg Identifier.raw h)
      simpa [keys, same, ne] using congrArg (fun t => #[x.raw] ++ t) ih

private theorem visit_step (owner : String) (pending : List JobId) (event : Event) :
    visit owner (keys pending) event = keys (step pending event) := by
  cases event with
  | register id =>
    simp only [visit, Pure.jobVisit, and_self, ite_true, contains_key, step, decide_eq_true_eq]
    by_cases h : id ∈ pending <;> simp [h, keys]
  | settle id =>
    simpa [visit, Pure.jobVisit, step] using erase_keys pending id

private theorem scan (owner : String) (pending : List JobId) (events : List Event) :
    events.foldl (visit owner) (keys pending) = keys (events.foldl step pending) := by
  induction events generalizing pending with
  | nil => rfl
  | cons e es ih => simpa [List.foldl, visit_step] using ih (step pending e)

def repair (owner : String) (events : List Event) : List Event :=
  (((events.foldl (visit owner) #[]).toList.filter (fun _ => Pure.jobEmit false)).map
    fun id => Event.settle ⟨id⟩)

theorem repair_agrees (owner : String) (events : List Event) : repair owner events = closers events := by
  unfold repair
  rw [show (#[] : Array String) = keys [] from rfl, scan]
  simp [keys, Pure.jobEmit, closers, List.map_map, Function.comp_def]

theorem cold_open (owner : String) (events : List Event) :
    (events ++ repair owner events).foldl (visit owner) #[] = #[] := by
  rw [show (#[] : Array String) = keys [] from rfl, scan, repair_agrees, cold_open_settles_all]

theorem second_open (owner : String) (events : List Event) :
    repair owner (events ++ repair owner events) = [] := by
  simpa only [repair_agrees] using second_open_adds_no_settlements events

theorem only_pending (owner : String) (events : List Event) :
    (∀ e ∈ repair owner events, ∃ id ∈ events.foldl step [], e = .settle id) ∧
    (repair owner events = [] ↔ events.foldl step [] = []) := by
  simpa only [repair_agrees] using closers_only_settle_pending events

#print axioms cold_open
#print axioms second_open
#print axioms only_pending
end DshJobs
