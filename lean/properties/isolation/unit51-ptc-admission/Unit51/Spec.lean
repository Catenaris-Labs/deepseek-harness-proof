import Unit51.Proofs

/-! The rules of `spec/isolation/unit51-ptc-admission.md` as theorems about the model.

`canStart` is the Worker launch, `belowLimits`, `reserve` and `release` the accounting of
pending callbacks. The original `2e39e70` and the fork `254a15c` agree on
this unit: its comparison shows no difference and no judge rejection on either. -/

open Lean

namespace Unit51.Spec

/-- A1, A2: no Worker starts without a sandbox command; with one it does. -/
theorem a1_no_runner : canStart true false = false :=
  no_runner 

theorem a2_ready : canStart true true = true :=
  ready_runner 


/-- A3, A4: a callback enters only below both the count and the byte budget. -/
theorem a3_bounds (n cap bytes next limit : Nat) :
    belowLimits n cap bytes next limit = true ↔ n < cap ∧ bytes + next ≤ limit :=
  admission_bounds (n := n) (cap := cap) (bytes := bytes) (next := next) (limit := limit)

theorem a3_full (cap used more maxBytes : Nat) : belowLimits cap cap used more maxBytes = false :=
  full_refuses (cap := cap) (used := used) (more := more) (maxBytes := maxBytes)

theorem a4_one_byte_over (count cap used next limit : Nat) (h : used + next = limit + 1) :
    belowLimits count cap used next limit = false :=
  one_byte_over_refuses (count := count) (cap := cap) (used := used) (next := next) (limit := limit) (h := h)

theorem a4_reservation (cap limit : Nat) (pending : List Reservation) (r : Reservation)
    (count : pending.length ≤ cap) (bytes : usedBytes pending ≤ limit) :
    (reserve cap limit pending r).length ≤ cap ∧ usedBytes (reserve cap limit pending r) ≤ limit :=
  reservation_preserves_both_bounds (cap := cap) (limit := limit) (pending := pending) (r := r) (count := count) (bytes := bytes)


/-- A5: a finished callback releases only its own reservation, once. -/
theorem a5_others (r : Reservation) (pending : List Reservation) (id : Nat)
    (other : r.id ≠ id) : r ∈ release pending id ↔ r ∈ pending :=
  release_preserves_other_reservations (r := r) (pending := pending) (id := id) (other := other)

theorem a5_duplicate (pending : List Reservation) (id : Nat) :
    release (release pending id) id = release pending id :=
  duplicate_release_is_inert (pending := pending) (id := id)

theorem a5_absent (pending : List Reservation) (id : Nat)
    (absent : ∀ r ∈ pending, r.id ≠ id) :
    release pending id = pending ∧ usedBytes (release pending id) = usedBytes pending :=
  release_absent_changes_no_accounting (pending := pending) (id := id) (absent := absent)

theorem a5_recovers (used completed next limit cap : Nat)
    (fits : used + next ≤ limit) (slot : 0 < cap) :
    belowLimits 0 cap (used + completed - completed) next limit = true :=
  release_recovers_capacity (used := used) (completed := completed) (next := next) (limit := limit) (cap := cap) (fits := fits) (slot := slot)


end Unit51.Spec
