import Lean.Data.Json

open Lean

namespace Unit20

inductive Session | a | b
  deriving DecidableEq

structure Entry where
  owner : Session
  seq : Nat
  payload : String
  visible : Bool := true
  deriving DecidableEq

structure Live where
  attempt : Nat
  fragments : List String
  deriving DecidableEq

structure Journal where
  owner : Session
  next : Nat := 0
  rows : List Entry := []
  gap : Bool := false
  live : Option Live := none
  deriving DecidableEq

def append (client : Journal) (entry : Entry) : Journal :=
  if entry.owner ≠ client.owner ∨ entry.seq < client.next then client
  else if entry.seq = client.next then
    { client with next := client.next + 1, rows := client.rows ++ [entry] }
  else { client with gap := true }

/-- A Web opening replaces the window at the server cursor and rehydrates the
active attempt separately from durable entries. -/
def openAt (owner : Session) (disk : List Entry) (next : Nat) (active : Option Live) : Journal :=
  ⟨owner, next, disk.filter (fun entry => decide (entry.owner = owner)), false, active⟩

def recover (client : Journal) (disk : List Entry) (next : Nat) (active : Option Live) : Journal :=
  openAt client.owner disk next active

theorem another_session_cannot_append (client : Journal) (entry : Entry)
    (different : entry.owner ≠ client.owner) : append client entry = client := by
  simp [append, different]

theorem repeated_or_late_entry_is_ignored (client : Journal) (entry : Entry)
    (older : entry.seq < client.next) : append client entry = client := by
  simp [append, older]

theorem forward_gap_does_not_skip_records (client : Journal) (entry : Entry)
    (owner : entry.owner = client.owner) (later : client.next < entry.seq) :
    append client entry = { client with gap := true } := by
  have notOlder : ¬ entry.seq < client.next := by omega
  have notNext : entry.seq ≠ client.next := by omega
  simp [append, owner, notOlder, notNext]

theorem accepting_next_entry_is_idempotent (client : Journal) (entry : Entry)
    (owner : entry.owner = client.owner) (next : entry.seq = client.next) :
    append (append client entry) entry = append client entry := by
  simp [append, owner, next]

theorem opening_filters_other_sessions (owner : Session) (disk : List Entry)
    (next : Nat) (active : Option Live) (record : Entry)
    (onScreen : record ∈ (openAt owner disk next active).rows) : record.owner = owner := by
  simpa [openAt] using (List.mem_filter.mp onScreen).2

theorem repeated_recovery_does_not_duplicate (client : Journal) (disk : List Entry)
    (next : Nat) (active : Option Live) :
    recover (recover client disk next active) disk next active = recover client disk next active := by
  rfl

theorem reconnect_recovers_the_same_disk_view_as_reload (client : Journal)
    (disk : List Entry) (next : Nat) (active : Option Live) :
    recover client disk next active = openAt client.owner disk next active := by
  rfl

theorem switching_replaces_previous_private_state (current : Journal) (selected : Session)
    (disk : List Entry) (next : Nat) :
    openAt selected disk next none = recover { current with owner := selected } disk next none := by
  rfl

theorem recovered_journal_ignores_already_covered_event (client : Journal) (disk : List Entry)
    (next : Nat) (active : Option Live) (entry : Entry) (covered : entry.seq < next) :
    append (recover client disk next active) entry = recover client disk next active := by
  apply repeated_or_late_entry_is_ignored
  exact covered

def Consecutive (owner : Session) : Nat → List Entry → Prop
  | _, [] => True
  | next, entry :: rest =>
    entry.owner = owner ∧ entry.seq = next ∧ Consecutive owner (next + 1) rest

theorem contiguous_tail_converges_without_loss_or_duplication (client : Journal) (tail : List Entry)
    (ordered : Consecutive client.owner client.next tail) :
    let repaired := tail.foldl append client
    repaired.rows = client.rows ++ tail ∧ repaired.next = client.next + tail.length := by
  induction tail generalizing client with
  | nil => simp
  | cons entry rest ih =>
    obtain ⟨owner, next, remaining⟩ := ordered
    let advanced : Journal := { client with next := client.next + 1, rows := client.rows ++ [entry] }
    have advance : append client entry = advanced := by simp [append, owner, next, advanced]
    obtain ⟨rows, cursor⟩ := ih advanced remaining
    refine ⟨?_, ?_⟩
    · simpa [List.foldl_cons, advance, advanced, List.append_assoc] using rows
    · simp only [List.foldl_cons, advance, cursor, advanced, List.length_cons]
      omega

inductive Outcome | completed | failed | cancelled

def displayedLive (client : Journal) : List String :=
  client.live.map Live.fragments |>.getD []

theorem opening_recovers_the_active_prefix (client : Journal) (disk : List Entry)
    (next : Nat) (active : Live) :
    displayedLive (recover client disk next (some active)) = active.fragments := by rfl

def displayedRows (client : Journal) : List Entry := client.rows.filter Entry.visible

def settle (client : Journal) (outcome : Outcome) (nextEntry : Entry) : Journal :=
  let client := { client with live := none }
  match outcome with
  | .completed | .cancelled => append client nextEntry
  | .failed => append client { nextEntry with visible := false }

theorem settled_view_has_no_transient_attempt (client : Journal) (outcome : Outcome)
    (entry : Entry) : displayedLive (settle client outcome entry) = [] := by
  cases outcome <;> simp [displayedLive, settle, append] <;> split <;> simp_all <;> split <;> simp_all

theorem failed_live_reply_does_not_enter_display_history (client : Journal) (entry : Entry) :
    displayedRows (settle client .failed entry) = displayedRows client := by
  by_cases owner : entry.owner = client.owner <;> by_cases past : entry.seq < client.next <;>
    by_cases next : entry.seq = client.next <;>
    simp [displayedRows, settle, append, owner, past, next]

theorem cancelled_reply_can_durably_keep_its_prefix (client : Journal) (entry : Entry)
    (owner : entry.owner = client.owner) (next : entry.seq = client.next) :
    (settle client .cancelled entry).rows = client.rows ++ [entry] := by
  simp [settle, append, owner, next]

inductive Lane | reply | tool
  deriving DecidableEq, FromJson

inductive Transition | reconnect | reload | switchSession
  deriving DecidableEq, FromJson

inductive Ending | complete | fail | cancel
  deriving DecidableEq, FromJson

structure Input where
  lane : Lane
  transition : Transition
  ending : Ending
  deriving FromJson

structure Observation where
  diskMarkers : List String
  shownMarkers : List String
  diskSeqs : List Nat
  wireSeqs : List Nat
  diskTools : List String
  shownTools : List String
  transientRows : Nat
  endReason : String
  deriving FromJson

structure Output where
  a : Observation
  b : Observation
  targetHeld : Bool
  recoveryAtRightBoundary : Bool
  stayedInOtherSession : Bool
  terminalView : Bool
  deriving FromJson

def agrees (observation : Observation) : Bool :=
  observation.diskMarkers == observation.shownMarkers &&
  observation.diskSeqs == observation.wireSeqs &&
  (match observation.diskSeqs with
   | [] => false
   | first :: _ => observation.diskSeqs == List.range' first observation.diskSeqs.length) &&
  observation.diskTools == observation.shownTools &&
  observation.transientRows == 0

def judge (i : Input) (out : Output) : Option String := do
  if !out.targetHeld || !out.recoveryAtRightBoundary || !out.stayedInOtherSession then
    return "the selected browser transition or the exact interrupted transmission was not exercised"
  if !agrees out.a || !agrees out.b then
    return "a recovered conversation differs from the durable events, loses their order or duplicates a result"
  let tools := if i.lane = .tool then ["u20-a-tool1", "u20-a-tool2"] else ["u20-a-tool1"]
  let results := if i.lane = .tool then ["U20_A_RESULT_1", "U20_A_RESULT_2"] else ["U20_A_RESULT_1"]
  let (reply, ending) := match i.ending with
    | .complete => (["U20_A_HEAD", "U20_A_MIDDLE", "U20_A_TAIL"], "completed")
    | .fail => ([], "error:AUTH")
    | .cancel => (["U20_A_HEAD", "U20_A_MIDDLE"], "aborted:user")
  if out.a.diskMarkers != ["U20_A_USER"] ++ results ++ reply || out.a.diskTools != tools
      || out.b.diskMarkers != ["U20_B_USER", "U20_B_RESULT_1", "U20_B_FINAL"] || out.b.diskTools != ["u20-b-tool1"] then
    return "a fixture message or tool result was lost or attached to a different session"
  if out.a.endReason != ending || out.b.endReason != "completed" || !out.terminalView then
    return "the browser or durable log did not settle to the expected terminal state"
  none

end Unit20
