import Unit22.Proofs

/-! The rules of `spec/delivery/unit22-file-delivery.md` as theorems about the model.

`declare` is the delivery a `present` call records; `cards` the cards a Session shows;
`readCurrent` and `workspaceSource` the file a card reads; `restart` a cold restart. The
original `2e39e70` and the fork `254a15c` agree on this unit: its comparison shows no
difference and no judge rejection on either. -/

open Lean

namespace Unit22.Spec

/-- D1: a successful delivery is recorded for its own Session, Turn and call; another
Session shows no card for it, and a same-named path resolves in each Session's own
workspace. -/
theorem d1_owner (owner : Owner) (callId : Model.ToolCallId) (files : List File) :
    declare owner callId (.success files) = [{ owner, callId, files }] ∧
      cards owner (declare owner callId (.success files)) = files :=
  ⟨success_records_the_original_owner_and_call owner callId files, card_reads_only_its_turn owner callId files⟩

theorem d1_isolated (declared viewed : Owner) (ne : declared ≠ viewed) (callId : Model.ToolCallId) (files : List File)
    (a b : Model.SessionId) (path aBytes bBytes : String) (different : b ≠ a) :
    cards viewed (declare declared callId (.success files)) = [] ∧
      workspaceSource b path [((a, path), aBytes), ((b, path), bBytes)] = some bBytes :=
  ⟨distinct_owners_never_share_cards declared viewed ne callId files,
    same_name_in_another_session_uses_its_own_source a b path aBytes bBytes different⟩

/-- D2: a card reads the current content, or reports it missing. -/
theorem d2_current (bytes : String) : readCurrent (some bytes) = .ok bytes ∧ readCurrent none = .error "missing" :=
  ⟨accessible_source_returns_current_bytes bytes, missing_source_returns_explicit_error⟩

/-- D3: a failed call, or a missing presenter, records nothing. -/
theorem d3_failed (owner : Owner) (callId : Model.ToolCallId) :
    declare owner callId .failure = [] ∧ declare owner callId .unavailable = [] :=
  ⟨failed_call_creates_no_declaration owner callId, unavailable_tool_creates_no_declaration owner callId⟩

/-- D4: a cold restart keeps the recorded cards and announcements, drops the live change
lists, and is idempotent. -/
theorem d4_restart (host : Host) (owner : Owner) :
    cards owner (restart host).durable = cards owner host.durable ∧
      (restart host).changeAnnouncements = host.changeAnnouncements ∧ (restart host).liveChanges = [] ∧
      restart (restart host) = restart host :=
  ⟨cold_restart_retains_declared_cards host owner, cold_restart_preserves_change_announcements host,
    cold_restart_drops_live_change_summaries host, repeating_restart_is_idempotent host⟩

end Unit22.Spec
