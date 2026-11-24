import Unit22.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit22

theorem success_records_the_original_owner_and_call (owner : Owner) (callId : Model.ToolCallId) (files : List File) :
    declare owner callId (.success files) = [{ owner, callId, files }] := by rfl

theorem failed_call_creates_no_declaration (owner : Owner) (callId : Model.ToolCallId) :
    declare owner callId .failure = [] := by rfl

theorem unavailable_tool_creates_no_declaration (owner : Owner) (callId : Model.ToolCallId) :
    declare owner callId .unavailable = [] := by rfl

theorem card_reads_only_its_turn (owner : Owner) (callId : Model.ToolCallId) (files : List File) :
    cards owner (declare owner callId (.success files)) = files := by
  simp [cards, declare]

theorem distinct_owners_never_share_cards (declared viewed : Owner) (ne : declared ≠ viewed)
    (callId : Model.ToolCallId) (files : List File) :
    cards viewed (declare declared callId (.success files)) = [] := by
  simp [cards, declare, ne]

theorem accessible_source_returns_current_bytes (bytes : String) : readCurrent (some bytes) = .ok bytes := by rfl

theorem missing_source_returns_explicit_error : readCurrent none = .error "missing" := by rfl

theorem same_name_in_another_session_uses_its_own_source
    (a b : Model.SessionId) (path aBytes bBytes : String) (different : b ≠ a) :
    workspaceSource b path [((a, path), aBytes), ((b, path), bBytes)] = some bBytes := by
  simp [workspaceSource, Ne.symm different]

theorem cold_restart_retains_declared_cards (host : Host) (owner : Owner) :
    cards owner (restart host).durable = cards owner host.durable := by rfl

theorem cold_restart_preserves_change_announcements (host : Host) :
    (restart host).changeAnnouncements = host.changeAnnouncements := by rfl

theorem cold_restart_drops_live_change_summaries (host : Host) : (restart host).liveChanges = [] := by rfl

theorem repeating_restart_is_idempotent (host : Host) : restart (restart host) = restart host := by rfl

/-- Delivery reads the current contents of the resolved source. -/
def sharedRefinement : Smh.FnRefinement
    (fun bytes : Option String => Model.deliverFrom false true bytes none) (readCurrent) where
  input := id
  output := fun bytes => bytes.elim (.error "missing") Except.ok
  agrees := by
    intro x
    cases x <;> rfl

def deliveryRefinement (watched : Owner) : Smh.Refinement
    (⟨⟨[],[],[]⟩,fileJournalStep⟩ : Smh.Machine Host FileJournalOp)
    (Model.historyFeed (α := List File) []) where
  state h := (h.durable.filter (fun d => decide (d.owner = watched))).map Declaration.files
  event
    | .present owner _ (.success files) => if owner = watched then some files else none
    | _ => none
  init := rfl
  step h e := by
    cases e with
    | restart => rfl
    | present o id r =>
      cases r <;> by_cases same : o = watched <;>
        simp [fileJournalStep, declare, List.filter_append, Model.historyFeed, same]

theorem session_cold_manifest (s : Model.SessionState) (ref : Model.FileRef) :
    (Model.sessionMachine.runFrom s [.service (.publish ref),.restart]).services.manifest =
      s.services.manifest ++ [ref] := rfl

def manifestProjection : Smh.Refinement
    (Model.sessionProtocol {} (fun ref => .service (.publish ref)))
    (Model.historyFeed (α := Model.FileRef) []) where
  state s := s.services.manifest
  event := some
  init := rfl
  step _ _ := rfl

theorem manifestProjectionMixed  :
    Model.servicesSlice.Tracks ((manifestProjection).state) :=
  Model.servicesSlice.tracks _ (fun _ => rfl)

private def manifestProjectionDecoder  : Model.DecoderFor (manifestProjection) where
  read
    | .service (.publish ref) => some ref
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; simp

def manifestProjectionExecution  : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution Model.servicesSlice (manifestProjection) (manifestProjectionDecoder)) :=
  Model.protocolExecutionProjection Model.servicesSlice (manifestProjection) (manifestProjectionMixed) (manifestProjectionDecoder)

theorem deliveryRefinementInHost (watched : Owner) :
    Model.HostSubstitution (deliveryRefinement watched) :=
  Model.substituteInHost _

theorem manifestProjectionInHost  (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (manifestProjectionExecution)) :=
  Model.replayInHost _

end Unit22
