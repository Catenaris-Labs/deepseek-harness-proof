import Model
import Lean.Data.Json
open Lean
namespace Unit51

attribute [local simp] Model.admitCallback

def canStart (confined available : Bool) := !confined || available
theorem no_runner : canStart true false = false := rfl
theorem ready_runner : canStart true true = true := rfl

def belowLimits (count cap bytes next limit : Nat) := Model.admitCallback count cap bytes next limit
theorem admission_bounds (n cap bytes next limit : Nat) :
    belowLimits n cap bytes next limit = true ↔ n < cap ∧ bytes + next ≤ limit := by simp [belowLimits]
theorem full_refuses (cap used more maxBytes : Nat) : belowLimits cap cap used more maxBytes = false := by simp [belowLimits]

theorem one_byte_over_refuses (count cap used next limit : Nat) (h : used + next = limit + 1) :
    belowLimits count cap used next limit = false := by simp [belowLimits, h]

theorem release_recovers_capacity (used completed next limit cap : Nat)
    (fits : used + next ≤ limit) (slot : 0 < cap) :
    belowLimits 0 cap (used + completed - completed) next limit = true := by
  simp [belowLimits, slot, fits]

/-- Outstanding reservations are keyed by callback identity. A duplicate
    completion cannot release a different in-flight reservation. -/
structure Reservation where
  id : Nat
  bytes : Nat
  deriving DecidableEq

def usedBytes (pending : List Reservation) := (pending.map Reservation.bytes).sum

def reserve (cap limit : Nat) (pending : List Reservation) (r : Reservation) :=
  if pending.any (fun x => x.id == r.id) || !belowLimits pending.length cap (usedBytes pending) r.bytes limit
  then pending else r :: pending

def release (pending : List Reservation) (id : Nat) :=
  pending.filter (fun r => r.id != id)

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

structure PtcAdmissionTrace where
  spawns : Nat
  calls : List String
  outcome : String
  wireBytes : Option (Nat × Nat) := none
  deriving FromJson

def judge (mode : String) (t : PtcAdmissionTrace) : Option String := Id.run do
  let byteCase := ["exact-bytes","over-bytes","released-bytes"].contains mode
  if !byteCase && !["unavailable","one","two"].contains mode then return some "mode"
  let starts := canStart true (mode != "unavailable")
  let mut second := belowLimits 1 (if mode == "one" then 1 else 2) 1 1 512
  if byteCase then
    let charge := fun (arg : String) => (toJson ([arg] : List String)).compress.utf8ByteSize
    let first := charge (String.ofList (List.replicate 680 '甲'))
    let next := charge (String.ofList (List.replicate 682 '乙') ++ (if mode == "exact-bytes" then "xx" else "xxx"))
    if t.wireBytes != some (first, next) then return some "wire sizes"
    let released := mode == "released-bytes"
    let reservations := reserve 4 4096 [] ⟨0,first⟩
    let pending := if released then release reservations 0 else reservations
    second := (reserve 4 4096 pending ⟨1,next⟩).any (fun r => r.id == 1)
  if t.spawns != (if starts then 1 else 0) then return some "worker admission"
  if t.calls != (if !starts then [] else if second then ["first","second"] else ["first"]) then return some "binding admission"
  if t.outcome != (if !starts then "sandbox-unavailable" else if second then "success" else "protocol") then return some "settlement"
  return none
structure WorkerInput where
  available : Bool
  maxCalls : Nat
  maxBytes : Nat
  args : List String
  sequential : Bool
  deriving FromJson

def predict (i : WorkerInput) : Json := Id.run do
  let mut pending := []
  let mut accepted : List Nat := []
  let starts := canStart true i.available
  if starts then
    for (text, id) in i.args.zipIdx do
      let bytes := (toJson [text]).compress.utf8ByteSize
      let reserved := reserve i.maxCalls i.maxBytes pending ⟨id,bytes⟩
      if !(reserved.any fun r => r.id == id) then break
      accepted := accepted ++ [id]
      pending := if i.sequential then release reserved id else reserved
  return Json.mkObj [("spawns", toJson (if starts then 1 else 0)), ("accepted", toJson accepted),
    ("outcome", toJson (if !starts then "sandbox-unavailable" else if accepted.length == i.args.length then "success" else "protocol"))]

inductive BindingOp | enter (id : Nat) | resolve (id : Nat)
  deriving FromJson

structure BindingScript where
  args : List String
  ops : List BindingOp
  deriving FromJson

def bindingSteps (s : BindingScript) : List Json := Id.run do
  let mut pending : List Reservation := []
  let mut rows := []
  for op in s.ops do
    match op with
    | .enter id =>
      if let some arg := s.args[id]? then
        pending := reserve 2 4096 pending ⟨id, (toJson [arg]).compress.utf8ByteSize⟩
    | .resolve id => pending := release pending id
    rows := rows ++ [Json.mkObj [("pending", toJson pending.length), ("bytes",toJson (usedBytes pending)),
      ("labels",toJson (pending.map Reservation.id).mergeSort)]]
  return rows

theorem release_absent_changes_no_accounting (pending : List Reservation) (id : Nat)
    (absent : ∀ r ∈ pending, r.id ≠ id) :
    release pending id = pending ∧ usedBytes (release pending id) = usedBytes pending := by
  have same : release pending id = pending := by
    apply List.filter_eq_self.mpr
    intro r member
    simp [absent r member]
  simp [same]

inductive CallbackOp | enter (r : Reservation) | release (id : Nat)
def reservationsStep (cap limit : Nat) (s : List Reservation) : CallbackOp → List Reservation
  | .enter r => reserve cap limit s r | .release id => release s id

def pairs (s : List Reservation) := s.map (fun r => (r.id,r.bytes))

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

def sessionTrace (k : Model.CardOccurrence) (cap limit : Nat) : Smh.Refinement Model.observedSession
    (Model.reservationBook cap limit) :=
  Model.observeUnit (reservationRefinement cap limit) (Model.onSurface k fun
    | .reservation (.enter id bytes) => some (.enter ⟨id,bytes⟩)
    | .reservation (.release id) => some (.release id)
    | _ => none)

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
