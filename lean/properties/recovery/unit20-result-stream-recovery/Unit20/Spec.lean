import Unit20.Proofs

/-! The rules of `spec/recovery/unit20-result-stream-recovery.md` as theorems about the
model.

`Journal` is a browser's view of one Session's records; `append`, `recover`, `openAt` and
`settle` are its transitions. The original `2e39e70` and the fork `254a15c` agree on this
unit: its comparison shows no difference and no judge rejection on either. -/

open Lean

namespace Unit20.Spec

/-- R1: records from another Session, repeated or covered records are ignored; a gap is
marked, never skipped; a contiguous tail is taken once, in order; recovery is idempotent
and equals a reload. -/
theorem r1_continuous (client : Journal) (entry : TimelineEntry) :
    (entry.owner ≠ client.owner → append client entry = client) ∧
      (entry.seq < client.next → append client entry = client) ∧
      (entry.owner = client.owner → client.next < entry.seq → append client entry = { client with gap := true }) :=
  ⟨another_session_cannot_append client entry, repeated_or_late_entry_is_ignored client entry,
    forward_gap_does_not_skip_records client entry⟩

theorem r1_tail (client : Journal) (tail : List TimelineEntry) (ordered : Consecutive client.owner client.next tail) :
    (tail.foldl append client).rows = client.rows ++ tail ∧ (tail.foldl append client).next = client.next + tail.length :=
  contiguous_tail_converges_without_loss_or_duplication client tail ordered

theorem r1_recover (client : Journal) (disk : List TimelineEntry) (next : Model.JournalSeq) (active : Option Live) :
    recover (recover client disk next active) disk next active = recover client disk next active ∧
      recover client disk next active = openAt client.owner disk next active :=
  ⟨repeated_recovery_does_not_duplicate client disk next active,
    reconnect_recovers_the_same_disk_view_as_reload client disk next active⟩

/-- R2: recovery rebuilds the active reply's delivered prefix. -/
theorem r2_active (client : Journal) (disk : List TimelineEntry) (next : Model.JournalSeq) (active : Live) :
    displayedLive (recover client disk next (some active)) = active.fragments :=
  opening_recovers_the_active_prefix client disk next active

/-- R3: a recovered view ignores records it already covers, so a durable tool result is
shown once, under its own call. -/
theorem r3_covered (client : Journal) (disk : List TimelineEntry) (next : Model.JournalSeq) (active : Option Live)
    (entry : TimelineEntry) (covered : entry.seq < next) :
    append (recover client disk next active) entry = recover client disk next active :=
  recovered_journal_ignores_already_covered_event client disk next active entry covered

/-- R4: a Session's view shows only its own records, and switching rebuilds it. -/
theorem r4_switch (owner : Session) (disk : List TimelineEntry) (next : Model.JournalSeq) (active : Option Live)
    (record : TimelineEntry) (onScreen : record ∈ (openAt owner disk next active).rows) (current : Journal) :
    record.owner = owner ∧ openAt owner disk next none = recover { current with owner := owner } disk next none :=
  ⟨opening_filters_other_sessions owner disk next active record onScreen,
    switching_replaces_previous_private_state current owner disk next⟩

/-- R5: a settled attempt leaves no transient reply; a failure adds nothing to the history;
a cancellation keeps the delivered prefix. -/
theorem r5_settle (client : Journal) (outcome : StreamOutcome) (entry : TimelineEntry) :
    displayedLive (settle client outcome entry) = [] ∧ displayedRows (settle client .failed entry) = displayedRows client :=
  ⟨settled_view_has_no_transient_attempt client outcome entry, failed_live_reply_does_not_enter_display_history client entry⟩

theorem r5_cancelled (client : Journal) (entry : TimelineEntry) (owner : entry.owner = client.owner) (next : entry.seq = client.next) :
    (settle client .cancelled entry).rows = client.rows ++ [entry] :=
  cancelled_reply_can_durably_keep_its_prefix client entry owner next

end Unit20.Spec
