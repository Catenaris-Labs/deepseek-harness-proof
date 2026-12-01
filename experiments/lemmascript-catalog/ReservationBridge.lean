import «ReservationProgram.types»
import Unit51

namespace DshReservations
open Unit51

abbrev Counts := Int × Int

def counters (pending : List Reservation) : Counts := (pending.length, usedBytes pending)

def enter (cap limit bytes : Nat) (s : Counts) : Counts :=
  if Pure.refuseBudget s.1 cap s.2 bytes limit then s
  else (Pure.incCount s.1, Pure.incUsed s.2 bytes)

def finish (bytes : Nat) (s : Counts) : Counts := (Pure.decCount s.1, Pure.decUsed s.2 bytes)

private theorem refuses (n cap used bytes limit : Nat) :
    Pure.refuseBudget n cap used bytes limit = !belowLimits n cap used bytes limit := by
  apply Bool.eq_iff_iff.mpr
  simp [Pure.refuseBudget, belowLimits, Model.admitCallback]
  omega

/-- The ID is the identity of this activation, fresh among pending activations.
    The real worker captures the size in the enclosing invocation's finally. -/
theorem enter_agrees (cap limit : Nat) (pending : List Reservation) (r : Reservation)
    (fresh : pending.any (fun x => x.id == r.id) = false) :
    enter cap limit r.bytes (counters pending) = counters (reserve cap limit pending r) := by
  unfold enter reserve
  simp only [counters, fresh, Bool.false_or, refuses]
  cases belowLimits pending.length cap (usedBytes pending) r.bytes limit <;>
    simp [Pure.incCount, Pure.incUsed, usedBytes, Int.add_comm]

theorem within_budget (cap limit : Nat) (pending : List Reservation) (r : Reservation)
    (fresh : pending.any (fun x => x.id == r.id) = false)
    (hc : pending.length ≤ cap) (hb : usedBytes pending ≤ limit) :
    let s := enter cap limit r.bytes (counters pending)
    s.1 ≤ cap ∧ s.2 ≤ limit := by
  rw [enter_agrees _ _ _ _ fresh]
  obtain ⟨a,b⟩ := reservation_preserves_both_bounds cap limit pending r hc hb
  simpa [counters] using And.intro a b

/-- Model one outstanding callback finishing among arbitrary others. Its
    own ID occurs once. The remaining IDs may be in either order. -/
theorem finish_agrees (before after : List Reservation) (r : Reservation)
    (a : ∀ x ∈ before, x.id ≠ r.id) (b : ∀ x ∈ after, x.id ≠ r.id) :
    finish r.bytes (counters (before ++ r :: after)) =
      counters (release (before ++ r :: after) r.id) := by
  have unchanged (xs : List Reservation) (h : ∀ x ∈ xs, x.id ≠ r.id) :
      xs.filter (fun x => x.id != r.id) = xs := List.filter_eq_self.mpr (by simpa using h)
  simp [release, List.filter_append, unchanged _ a, unchanged _ b, finish, counters,
    usedBytes, Pure.decCount, Pure.decUsed, List.sum_append]
  omega

theorem other_stays (before after : List Reservation) (r other : Reservation)
    (different : other.id ≠ r.id) (a : ∀ x ∈ before, x.id ≠ r.id) (b : ∀ x ∈ after, x.id ≠ r.id) :
    let pending := before ++ r :: after
    finish r.bytes (counters pending) = counters (release pending r.id) ∧
      (other ∈ release pending r.id ↔ other ∈ pending) :=
  ⟨finish_agrees _ _ _ a b, release_preserves_other_reservations _ _ _ different⟩

end DshReservations
