import Unit51.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit51

attribute [local simp] Model.admitCallback

theorem no_runner : canStart true false = false := rfl

theorem ready_runner : canStart true true = true := rfl

theorem admission_bounds (n cap bytes next limit : Nat) :
    belowLimits n cap bytes next limit = true ↔ n < cap ∧ bytes + next ≤ limit := by simp [belowLimits]

theorem full_refuses (cap used more maxBytes : Nat) : belowLimits cap cap used more maxBytes = false := by simp [belowLimits]

theorem one_byte_over_refuses (count cap used next limit : Nat) (h : used + next = limit + 1) :
    belowLimits count cap used next limit = false := by simp [belowLimits, h]

theorem release_recovers_capacity (used completed next limit cap : Nat)
    (fits : used + next ≤ limit) (slot : 0 < cap) :
    belowLimits 0 cap (used + completed - completed) next limit = true := by
  simp [belowLimits, slot, fits]

theorem reservation_preserves_both_bounds (cap limit : Nat) (pending : List Reservation) (r : Reservation)
    (count : pending.length ≤ cap) (bytes : usedBytes pending ≤ limit) :
    (reserve cap limit pending r).length ≤ cap ∧ usedBytes (reserve cap limit pending r) ≤ limit := by
  unfold reserve
  split
  · exact ⟨count, bytes⟩
  · rename_i h
    simp [belowLimits] at h
    simp [usedBytes] at *
    omega

theorem duplicate_release_is_inert (pending : List Reservation) (id : Nat) :
    release (release pending id) id = release pending id := by simp [release, List.filter_filter]

theorem release_preserves_other_reservations (r : Reservation) (pending : List Reservation) (id : Nat)
    (other : r.id ≠ id) : r ∈ release pending id ↔ r ∈ pending := by simp [release, other]

theorem release_absent_changes_no_accounting (pending : List Reservation) (id : Nat)
    (absent : ∀ r ∈ pending, r.id ≠ id) :
    release pending id = pending ∧ usedBytes (release pending id) = usedBytes pending := by
  have same : release pending id = pending := by
    apply List.filter_eq_self.mpr
    intro r member
    simp [absent r member]
  simp [same]

def reservationRefinement (cap limit : Nat) : Smh.Refinement
    (⟨[],reservationsStep cap limit⟩ : Smh.Machine (List Reservation) CallbackOp)
    (Model.reservationBook cap limit) where
  state := pairs
  event | .enter r => some (.enter r.id r.bytes) | .release id => some (.release id)
  init := rfl
  step s op := by
    cases op with
    | enter r => simp [reservationsStep,reserve,belowLimits,usedBytes,pairs,Model.reservationBook,
        List.map_map,Function.comp_def,List.any_map] <;> grind
    | release id =>
      induction s with
      | nil => rfl
      | cons r rest ih =>
        cases eq : r.id == id <;>
          simp [pairs,reservationsStep,release,Model.reservationBook,eq, bne] at ih ⊢ <;> exact ih

def sessionLimits (k : Model.CardOccurrence) (cap limit : Nat) : Smh.Refinement
    (Model.inFlightProtocol k {capacity := cap,byteLimit := limit} Model.SurfaceOp.reservation)
    (⟨(cap,limit,[]),fun (st : Nat × Nat × List (Nat × Nat)) e =>
      (st.1,st.2.1,(Model.reservationBook st.1 st.2.1).step st.2.2 e)⟩ : Smh.Machine _ Model.ReservationOp) where
  state s := ((s.val.surfaces k).policy.capacity,(s.val.surfaces k).policy.byteLimit,(s.val.surfaces k).reservations)
  event := some
  init := rfl
  step s e := by
    simp [Model.inFlightProtocol,s.property,Model.sessionStep,Model.surfaceStep,Model.putAt]

theorem sessionLimitsMixed (k : Model.CardOccurrence) (cap limit : Nat) :
    (Model.surfaceSlice k).Tracks (Model.whenLive k (sessionLimits k cap limit).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

private def sessionLimitsDecoder (k : Model.CardOccurrence) (cap limit : Nat) : Model.LiveDecoderFor (sessionLimits k cap limit) where
  read
    | .signal j (.reservation val) => if j = k then some val else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; simp

def sessionLimitsExecution (k : Model.CardOccurrence) (cap limit : Nat) : Smh.Refinement Model.sessionMachine
    (Model.liveExecution k (Model.surfaceSlice k) (sessionLimits k cap limit) (sessionLimitsDecoder k cap limit)) :=
  Model.liveExecutionProjection k (Model.surfaceSlice k) (sessionLimits k cap limit) (sessionLimitsMixed k cap limit) (sessionLimitsDecoder k cap limit)

theorem reservationRefinementInHost (cap limit : Nat) :
    Model.HostSubstitution (reservationRefinement cap limit) :=
  Model.substituteInHost _

theorem sessionLimitsInHost (k : Model.CardOccurrence) (cap limit : Nat) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionLimitsExecution k cap limit)) :=
  Model.replayInHost _

end Unit51
