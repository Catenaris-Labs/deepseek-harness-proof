import Unit20.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit20

attribute [local simp] Model.published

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

theorem opening_recovers_the_active_prefix (client : Journal) (disk : List TimelineEntry)
    (next : Model.JournalSeq) (active : Live) :
    displayedLive (recover client disk next (some active)) = active.fragments := by rfl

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

theorem projected_reply_at_settlement (sid : Session) (fragments : List String) :
    projectedReply sid fragments .completed = fragments ∧
    projectedReply sid fragments .cancelled = fragments ∧ projectedReply sid fragments .failed = [] := by
  simp [projectedReply, openAt, settle, append, displayedRows, displayedLive]

theorem foreign_fragment_keeps_cursor (s : StreamCursor) (i : Nat) :
    frameStep s (.fragment false i) = (s,"silent") := by
  cases h : s.next <;> simp [frameStep,h]

theorem reopened_cursor_accepts_next_fragment (s : StreamCursor) (n : Nat) :
    frameStep (frameStep s (.openAt n)).1 (.fragment true n) =
      (⟨some (n+1),none,false⟩,"transient") := by simp [frameStep]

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
