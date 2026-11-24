import Model
import Lean.Data.Json

open Lean

namespace Unit20

attribute [local simp] Model.published

inductive Session | a | b
  deriving DecidableEq

structure TimelineEntry where
  owner : Session
  seq : Model.JournalSeq
  payload : String
  visible : Bool := true
  deriving DecidableEq

structure Live where
  attempt : Nat
  fragments : List String
  deriving DecidableEq

structure Journal where
  owner : Session
  next : Model.JournalSeq := 0
  rows : List TimelineEntry := []
  gap : Bool := false
  live : Option Live := none
  deriving DecidableEq

def append (client : Journal) (entry : TimelineEntry) : Journal :=
  if entry.owner ≠ client.owner ∨ entry.seq < client.next then client
  else if entry.seq = client.next then
    { client with next := client.next + 1, rows := client.rows ++ [entry] }
  else { client with gap := true }

/-- A Web opening replaces the window at the server cursor and rehydrates the
active attempt separately from durable entries. -/
def openAt (owner : Session) (disk : List TimelineEntry) (next : Model.JournalSeq) (active : Option Live) : Journal :=
  ⟨owner, next, disk.filter (fun entry => decide (entry.owner = owner)), false, active⟩

def recover (client : Journal) (disk : List TimelineEntry) (next : Model.JournalSeq) (active : Option Live) : Journal :=
  openAt client.owner disk next active

theorem another_session_cannot_append (client : Journal) (entry : TimelineEntry)
    (different : entry.owner ≠ client.owner) : append client entry = client := by
  simp [append, different]

theorem repeated_or_late_entry_is_ignored (client : Journal) (entry : TimelineEntry)
    (older : entry.seq < client.next) : append client entry = client := by
  simp [append, older]

theorem forward_gap_does_not_skip_records (client : Journal) (entry : TimelineEntry)
    (owner : entry.owner = client.owner) (later : client.next < entry.seq) :
    append client entry = { client with gap := true } := by
  have notOlder : ¬ entry.seq < client.next := Nat.not_lt_of_gt later
  have notNext : entry.seq ≠ client.next := Nat.ne_of_gt later
  simp [append, owner, notOlder, notNext]

theorem accepting_next_entry_is_idempotent (client : Journal) (entry : TimelineEntry)
    (owner : entry.owner = client.owner) (next : entry.seq = client.next) :
    append (append client entry) entry = append client entry := by
  simp [append, owner, next]

theorem opening_filters_other_sessions (owner : Session) (disk : List TimelineEntry)
    (next : Model.JournalSeq) (active : Option Live) (record : TimelineEntry)
    (onScreen : record ∈ (openAt owner disk next active).rows) : record.owner = owner := by
  simpa [openAt] using (List.mem_filter.mp onScreen).2

theorem repeated_recovery_does_not_duplicate (client : Journal) (disk : List TimelineEntry)
    (next : Model.JournalSeq) (active : Option Live) :
    recover (recover client disk next active) disk next active = recover client disk next active := by
  rfl

theorem reconnect_recovers_the_same_disk_view_as_reload (client : Journal)
    (disk : List TimelineEntry) (next : Model.JournalSeq) (active : Option Live) :
    recover client disk next active = openAt client.owner disk next active := by
  rfl

theorem switching_replaces_previous_private_state (current : Journal) (selected : Session)
    (disk : List TimelineEntry) (next : Model.JournalSeq) :
    openAt selected disk next none = recover { current with owner := selected } disk next none := by
  rfl

theorem recovered_journal_ignores_already_covered_event (client : Journal) (disk : List TimelineEntry)
    (next : Model.JournalSeq) (active : Option Live) (entry : TimelineEntry) (covered : entry.seq < next) :
    append (recover client disk next active) entry = recover client disk next active := by
  apply repeated_or_late_entry_is_ignored
  exact covered

def Consecutive (owner : Session) : Nat → List TimelineEntry → Prop
  | _, [] => True
  | next, entry :: rest =>
    entry.owner = owner ∧ entry.seq = next ∧ Consecutive owner (next + 1) rest

theorem contiguous_tail_converges_without_loss_or_duplication (client : Journal) (tail : List TimelineEntry)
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
      exact Nat.add_right_comm _ 1 _

inductive StreamOutcome | completed | failed | cancelled

def displayedLive (client : Journal) : List String :=
  client.live.map Live.fragments |>.getD []

theorem opening_recovers_the_active_prefix (client : Journal) (disk : List TimelineEntry)
    (next : Model.JournalSeq) (active : Live) :
    displayedLive (recover client disk next (some active)) = active.fragments := by rfl

def displayedRows (client : Journal) : List TimelineEntry := Model.published TimelineEntry.visible client.rows

def settle (client : Journal) (outcome : StreamOutcome) (nextEntry : TimelineEntry) : Journal :=
  let client := { client with live := none }
  match outcome with
  | .completed | .cancelled => append client nextEntry
  | .failed => append client { nextEntry with visible := false }

theorem settled_view_has_no_transient_attempt (client : Journal) (outcome : StreamOutcome)
    (entry : TimelineEntry) : displayedLive (settle client outcome entry) = [] := by
  cases outcome <;> simp [displayedLive, settle, append] <;> split <;> simp_all <;> split <;> simp_all

theorem failed_live_reply_does_not_enter_display_history (client : Journal) (entry : TimelineEntry) :
    displayedRows (settle client .failed entry) = displayedRows client := by
  by_cases owner : entry.owner = client.owner <;> by_cases past : entry.seq < client.next <;>
    by_cases next : entry.seq = client.next <;>
    simp [displayedRows, settle, append, owner, past, next]

theorem cancelled_reply_can_durably_keep_its_prefix (client : Journal) (entry : TimelineEntry)
    (owner : entry.owner = client.owner) (next : entry.seq = client.next) :
    (settle client .cancelled entry).rows = client.rows ++ [entry] := by
  simp [settle, append, owner, next]

inductive Lane | reply | tool
  deriving DecidableEq, FromJson

inductive Transition | reconnect | reload | switchSession
  deriving DecidableEq, FromJson

inductive Ending | complete | fail | cancel
  deriving DecidableEq, FromJson

structure ResultStreamInput where
  lane : Lane
  transition : Transition
  ending : Ending
  deriving FromJson

structure ResultStreamObservation where
  diskMarkers : List String
  shownMarkers : List String
  diskSeqs : List Nat
  wireSeqs : List Nat
  diskTools : List String
  shownTools : List String
  transientRows : Nat
  endReason : String
  deriving FromJson

structure ResultStreamOutput where
  a : ResultStreamObservation
  b : ResultStreamObservation
  targetHeld : Bool
  recoveryAtRightBoundary : Bool
  stayedInOtherSession : Bool
  terminalView : Bool
  deriving FromJson

def agrees (observation : ResultStreamObservation) : Bool :=
  observation.diskMarkers == observation.shownMarkers &&
  observation.diskSeqs == observation.wireSeqs &&
  (match observation.diskSeqs with
   | [] => false
   | first :: _ => observation.diskSeqs == List.range' first observation.diskSeqs.length) &&
  observation.diskTools == observation.shownTools &&
  observation.transientRows == 0

/-- One committed assistant row can contain several observed text markers.
    Settle the attempt once and project its fragments only if that row is visible. -/
def projectedReply (sid : Session) (fragments : List String) (ending : StreamOutcome) : List String :=
  let active := openAt sid [] 0 (some ⟨0, fragments⟩)
  let final := settle active ending ⟨sid, 0, "assistant/message", true⟩
  if (displayedRows final).isEmpty then [] else displayedLive active

theorem projected_reply_at_settlement (sid : Session) (fragments : List String) :
    projectedReply sid fragments .completed = fragments ∧
    projectedReply sid fragments .cancelled = fragments ∧ projectedReply sid fragments .failed = [] := by
  simp [projectedReply, openAt, settle, append, displayedRows, displayedLive]

def judge (i : ResultStreamInput) (out : ResultStreamOutput) : Option String := do
  if !out.targetHeld || !out.recoveryAtRightBoundary || !out.stayedInOtherSession then
    return "the selected browser transition or the exact interrupted transmission was not exercised"
  if !agrees out.a || !agrees out.b then
    return "a recovered conversation differs from the durable events, loses their order or duplicates a result"
  let tools := if i.lane = .tool then ["u20-a-tool1", "u20-a-tool2"] else ["u20-a-tool1"]
  let results := if i.lane = .tool then ["U20_A_RESULT_1", "U20_A_RESULT_2"] else ["U20_A_RESULT_1"]
  let (fragments, terminal, ending) := match i.ending with
    | .complete => (["U20_A_HEAD", "U20_A_MIDDLE", "U20_A_TAIL"], StreamOutcome.completed, "completed")
    | .fail => (["U20_A_HEAD", "U20_A_MIDDLE"], StreamOutcome.failed, "error:AUTH")
    | .cancel => (["U20_A_HEAD", "U20_A_MIDDLE"], StreamOutcome.cancelled, "aborted:user")
  if out.a.diskMarkers != ("U20_A_USER" :: results) ++ projectedReply .a fragments terminal || out.a.diskTools != tools
      || out.b.diskMarkers != ["U20_B_USER", "U20_B_RESULT_1", "U20_B_FINAL"] || out.b.diskTools != ["u20-b-tool1"] then
    return "a fixture message or tool result was lost or attached to a different session"
  if out.a.endReason != ending || out.b.endReason != "completed" || !out.terminalView then
    return "the browser or durable log did not settle to the expected terminal state"
  none

def predict (i : ResultStreamInput) : Json := Id.run do
  let tools := if i.lane = .tool then ["u20-a-tool1", "u20-a-tool2"] else ["u20-a-tool1"]
  let results := if i.lane = .tool then ["U20_A_RESULT_1", "U20_A_RESULT_2"] else ["U20_A_RESULT_1"]
  let (fragments, terminal, ending) := match i.ending with
    | .complete => (["U20_A_HEAD", "U20_A_MIDDLE", "U20_A_TAIL"], StreamOutcome.completed, "completed")
    | .fail => (["U20_A_HEAD", "U20_A_MIDDLE"], StreamOutcome.failed, "error:AUTH")
    | .cancel => (["U20_A_HEAD", "U20_A_MIDDLE"], StreamOutcome.cancelled, "aborted:user")

  return Json.mkObj [("markers", toJson (("U20_A_USER" :: results) ++ projectedReply .a fragments terminal)),
    ("tools", toJson tools), ("end", toJson ending)]

/-- Dense frame indices address one live attempt. The fixture can reopen at a
    supplied dense cursor, or drop the attempt entirely when switching away. -/
inductive FrameOp
  | openAt (next : Model.JournalSeq) | switchAway | fragment (ours : Bool) (index : Nat)
  | durable (ending : Ending) | finish (ending : Ending) (index : Nat) | closeStep
  deriving FromJson
structure StreamCursor where
  next : Option Nat := none
  pending : Option Ending := none
  retained : Bool := false
  deriving DecidableEq

def frameStep (s : StreamCursor) : FrameOp → StreamCursor × String
  | .openAt n => (⟨some n,none,false⟩,"open")
  | .switchAway => ({}, "open")
  | .fragment ours i =>
    match s.next with
    | none => (s,"silent")
    | some n => if !ours then (s,"silent") else if i == n then ({s with next := some (n+1)},"transient")
                else (s,"rebaseline")
  | .durable e =>
    if s.next.isNone then (s,"publish") else if s.pending.isSome then (s,"rebaseline")
    else ({s with pending := some e},"silent")
  | .finish e i =>
    match s.next with
    | none => (s,"silent")
    | some n =>
      let closed := {s with next := none}
      if n != i || s.pending != some e then (closed,"rebaseline")
      else if e == .complete then (⟨none,none,true⟩,"publish") else ({},"settlement")
  | .closeStep => ({s with retained := false}, if s.retained then "retire" else "publish")

def frameOutputs (events : List FrameOp) : List String := go {} events
where
  go (state : StreamCursor) : List FrameOp → List String
    | [] => []
    | op :: rest =>
      let (next, action) := frameStep state op
      action :: go next rest

theorem foreign_fragment_keeps_cursor (s : StreamCursor) (i : Nat) :
    frameStep s (.fragment false i) = (s,"silent") := by
  cases h : s.next <;> simp [frameStep,h]

theorem reopened_cursor_accepts_next_fragment (s : StreamCursor) (n : Nat) :
    frameStep (frameStep s (.openAt n)).1 (.fragment true n) =
      (⟨some (n+1),none,false⟩,"transient") := by simp [frameStep]


/-- Count the target on screen, and in A's committed history. The held
reply is transient; a held tool result already belongs to the journal. -/
def cutStages (i : ResultStreamInput) : List (Nat × Nat) :=
  let isTool := decide (i.lane = .tool)
  let disk := if isTool then [TimelineEntry.mk .a 0 "target" true] else []
  let live : Option Live := if isTool then none else some ⟨0,["target"]⟩
  let a := recover (openAt .a [] 0 none) disk disk.length live
  let b := openAt .b disk 0 none
  let count := fun (j : Journal) => (displayedRows j).length + (displayedLive j).length
  if i.transition = .switchSession then [(0,0),(count b,0)]
  else [(0,0),(0,disk.length),(count a,disk.length)]

def otherSession (finalText : String) : List String :=
  ["U20_B_USER","U20_B_RESULT_1"] ++ projectedReply .b [finalText] .completed

/-- The wire address selects the journal. Gap repair is held until the input releases its page. -/
structure WireEntry where
  channel : String
  seq : Model.JournalSeq
  deriving FromJson

def durableSteps (ops : List WireEntry) : List Json := Id.run do
  let mut journal := openAt .a [] 0 none
  let mut repairs : List Nat := []
  let mut rows := #[]
  for op in ops do
    if op.channel == "repair" then
      let disk := (List.range (op.seq + 1)).map fun seq => (⟨.a, seq, toString seq, true⟩ : TimelineEntry)
      journal := recover journal disk disk.length none
    else
      let owner := if op.channel == "a" then Session.a else Session.b
      let before := journal.gap
      journal := append journal ⟨owner, op.seq, toString op.seq, true⟩
      if !before && journal.gap then repairs := repairs ++ [op.seq]
    rows := rows.push <| Json.mkObj [("entries", toJson (journal.rows.map TimelineEntry.seq)), ("repairs", toJson repairs)]
  return rows.toList

/-- The stream cursor ignores foreign/old records, latches a forward gap,
    and resets on a fresh snapshot. The payload and live model attempt are hidden. -/
inductive StreamFrame | row (e : TimelineEntry) | openAt (disk : List TimelineEntry) (n : Nat) (live : Option Live)

def journalFrameStep (j : Journal) : StreamFrame → Journal
  | .row e => append j e
  | .openAt disk n live => recover j disk n live

def streamCursorRefinement (owner : Session) : Smh.Refinement
    (⟨⟨owner,0,[],false,none⟩,journalFrameStep⟩ : Smh.Machine Journal StreamFrame)
    (Model.journalCursor (κ := Session) owner) where
  state j := (j.owner,j.next,j.gap)
  event | .row e => some (.row e.owner e.seq) | .openAt _ n _ => some (.openAt n)
  init := rfl
  step j e := by
    cases e with
    | openAt disk n live => rfl
    | row entry =>
      by_cases same : entry.owner = j.owner <;> by_cases old : entry.seq < j.next <;>
        by_cases next : entry.seq = j.next <;>
        simp [journalFrameStep,append,Model.journalCursor,same,old,next]

def sessionTrace (owner : Session) (localId : Model.SessionId) (k : Model.CardOccurrence) : Smh.Refinement Model.observedSession
    (Model.journalCursor (κ := Session) owner) :=
  Model.observeUnit (streamCursorRefinement owner) (Model.onSurface k fun
    | .durableRow sid seq text => some (.row ⟨if sid = localId then owner else (match owner with | .a => .b | .b => .a),seq,text,true⟩)
    | .openJournal sid n => if sid = localId then some (.openAt [] n none) else none
    | _ => none)

def sessionNextRow (k : Model.CardOccurrence) (owner : Model.SessionId) : Smh.Refinement
    (Model.sessionProtocol {} (fun e : Model.CursorEvent Model.SessionId => match e with
      | .row sid n => .signal k (.durableRow sid n "") | .openAt n => .signal k (.openJournal owner n)))
    (Model.journalCursor owner) where
  state s := (owner,(s.surfaces k).cursors owner)
  event := some
  init := rfl
  step s e := by
    cases e with
    | openAt => simp [Model.sessionProtocol,Model.sessionStep,Model.surfaceStep,Model.putAt,Model.journalCursor]
    | row sid n => by_cases h : owner = sid <;> simp [Model.sessionProtocol,Model.sessionStep,Model.surfaceStep,Model.putAt,Model.journalCursor,h,Ne.symm] <;> grind

theorem sessionNextRowMixed (k : Model.CardOccurrence) (owner : Model.SessionId) :
    (Model.surfaceSlice k).Tracks ((sessionNextRow k owner).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

private def sessionNextRowDecoder (k : Model.CardOccurrence) (owner : Model.SessionId) : Model.DecoderFor (sessionNextRow k owner) where
  read
    | .signal j (.durableRow sid seq "") => if j = k then some (.row sid seq) else none
    | .signal j (.openJournal sid seq) => if j = k ∧ sid = owner then some (.openAt seq) else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; cases x <;> simp

def sessionNextRowExecution (k : Model.CardOccurrence) (owner : Model.SessionId) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution (Model.surfaceSlice k) (sessionNextRow k owner) (sessionNextRowDecoder k owner)) :=
  Model.protocolExecutionProjection (Model.surfaceSlice k) (sessionNextRow k owner) (sessionNextRowMixed k owner) (sessionNextRowDecoder k owner)

theorem streamCursorRefinementInHost (owner : Session) :
    Model.HostSubstitution (streamCursorRefinement owner) :=
  Model.substituteInHost _

theorem sessionNextRowInHost (k : Model.CardOccurrence) (owner : Model.SessionId) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionNextRowExecution k owner)) :=
  Model.replayInHost _

end Unit20
