import Unit30.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit30

theorem stopped_body_discards_value (k : TurnCallKey) (v : String) :
    finish ⟨k,.stopping⟩ k v = ⟨k,.aborted⟩ := by simp [finish]

theorem outstanding_body_blocks_new_call (k : TurnCallKey) (t : Nat) :
    wake ⟨k,.stopping⟩ t k.callId = none := by simp [wake]

theorem wake_reuses_id_in_fresh_turn (k : TurnCallKey) (t : Nat) (h : k.turn < t) :
    wake ⟨k,.aborted⟩ t k.callId = some ⟨{k with turn := t}, .running⟩ := by simp [wake, h]

theorem stale_return_preserves_new_slot (s : ChildRun) (old : TurnCallKey) (v : String)
    (h : old.turn ≠ s.key.turn) : finish s old v = s := by
  have ne : old ≠ s.key := fun eq => h (congrArg TurnCallKey.turn eq)
  simp [finish, ne]

theorem stale_return_cannot_change_notice (s : ChildRun) (old : TurnCallKey) (v : String)
    (h : old.turn ≠ s.key.turn) : publish (finish s old v) = publish s := by
  rw [stale_return_preserves_new_slot _ _ _ h]

theorem distinct_turns_keep_both_cards (cards : Cards) (old newResult : ChildAudit)
    (turns : old.key.turn ≠ newResult.key.turn) :
    let shown := recordResult (recordResult cards old) newResult
    shown old.key = some (cardOf old) ∧ shown newResult.key = some (cardOf newResult) := by
  have different : old.key ≠ newResult.key := fun eq => turns (congrArg TurnCallKey.turn eq)
  simp [recordResult, different]

theorem reused_call_renders_cancel_then_success (session : Model.SessionId) (id : Model.ToolCallId) (value : String) (t u : Nat)
    (later : t < u) :
    let a : TurnCallKey := ⟨session, t, id⟩
    let b : TurnCallKey := ⟨session, u, id⟩
    render [a, b] [⟨a, true, some "ABORTED", []⟩, ⟨b, false, none, [value]⟩] =
      [⟨⟨t, id, "error", []⟩, true⟩, ⟨⟨u, id, "ok", [value]⟩, false⟩] := by
  have different : (TurnCallKey.mk session t id) ≠ (TurnCallKey.mk session u id) :=
    fun eq => (Nat.ne_of_lt later) (congrArg TurnCallKey.turn eq)
  simp [render, recordResult, cardOf, different]

/-- Only an aborted slot can wake in a later turn. -/
def sharedRefinement (s : ChildRun) (id : Model.ToolCallId) : Smh.FnRefinement
    (fun turn => Model.acceptedValue (decide (s.phase = .aborted ∧ s.key.turn < turn)) (ChildRun.mk {s.key with turn, callId := id} .running)) (fun turn => wake s turn id) where
  input := _root_.id
  output := _root_.id
  agrees := by
    intro x
    simp [wake, Model.acceptedValue]

def completionRefinement (s : ChildRun) : Smh.FnRefinement
    (fun value => Model.finishChild value s.phase) (fun value => (finish s s.key value).phase) where
  input := id
  output := id
  agrees v := by cases h : s.phase <;> simp [finish, Model.finishChild, h]

def noticeRefinement (session : Model.SessionId) (turn : Nat) (callId : Model.ToolCallId) : Smh.FnRefinement
    (Model.childNotice session) (fun p => publish ⟨⟨session, turn, callId⟩, p⟩) where
  input := id
  output := Option.toList
  agrees p := by cases p <;> rfl

/-- Compare the unit's actual renderer with the two shared card policies on
    the same cancellation and re-wake trace, for any later turn and value. -/
theorem shared_cross_turn_cards (session : Model.SessionId) (id : Model.ToolCallId) (value : String) (t u : Nat) (later : t < u) :
    let a : Model.CardOccurrence := ⟨t, 1, id⟩
    let b : Model.CardOccurrence := ⟨u, 1, id⟩
    let old : ChildAudit := ⟨⟨session,t,id⟩, true, some "ABORTED", []⟩
    let fresh : ChildAudit := ⟨⟨session,u,id⟩, false, none, [value]⟩
    let events := Model.cardHistory a b (cardOf old) (cardOf fresh)
    Model.visibleRows [a,b] Model.CardOccurrence.callId
        ((Model.cards Model.CardOccurrence.callId CancellationCard).run events) = [(a,cardOf fresh)] ∧
      (Model.visibleRows [a,b] _root_.id ((Model.cards _root_.id CancellationCard).run events)).map Prod.snd =
        render [old.key, fresh.key] [old, fresh] := by
  dsimp only
  have ne : (Model.CardOccurrence.mk t 1 id) ≠ ⟨u,1,id⟩ :=
    fun eq => (Nat.ne_of_lt later) (congrArg Model.CardOccurrence.turn eq)
  let x := cardOf ⟨⟨session,t,id⟩, true, some "ABORTED", []⟩
  let y := cardOf ⟨⟨session,u,id⟩, false, none, [value]⟩
  obtain ⟨oldPolicy, fixedPolicy⟩ := Model.reused_card_rows ⟨t,1,id⟩ ⟨u,1,id⟩ x y rfl ne
  constructor
  · exact oldPolicy
  · rw [fixedPolicy, reused_call_renders_cancel_then_success session id value t u later]
    rfl

def occurrenceRefinement (s : Model.SessionState) (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol s runOp) (slotMachine ((s.runs k).map (·.phase))) where
  state x := (x.runs k).map (·.phase)
  event
    | .stop key => if k = key then some none else none
    | .finish key v => if k = key then some (some v) else none
  init := rfl
  step x e := by
    cases e with
    | stop key =>
      by_cases same : k = key
      · subst key; cases h : x.runs k with
        | none => simp [Model.sessionProtocol, runOp, Model.sessionStep, Model.updateRun, Model.putAt, slotMachine, h]
        | some r =>
          cases phase : r.phase <;> simp [Model.sessionProtocol, runOp, Model.sessionStep, Model.updateRun,
            Model.putAt, Model.RunSlot.stop, Model.stopChild, slotMachine, h, phase]
      · simp [Model.sessionProtocol, runOp, Model.sessionStep, Model.updateRun, Model.putAt, same]
    | finish key v =>
      by_cases same : k = key <;> simp [Model.sessionProtocol, runOp, Model.sessionStep, Model.updateRun,
        Model.putAt, slotMachine, same, Option.map_map, Function.comp_def]

/-- The stale-event trace may be arbitrarily long. The public IDs may coincide;
    replies still carry the old approval ID. This projection preserves the full
    fresh row and its approval, including arguments, outcome and parent linkage. -/
def staleRefinement (s : Model.SessionState) (old fresh : Model.CardOccurrence)
    (a b : Model.ApprovalId) (apart : fresh ≠ old) (asks : b ≠ a) : Smh.Refinement
    (Model.sessionProtocol s (Model.staleOp old a))
    (Model.currentValue (s.runs fresh,s.asks b)) where
  state state := (state.runs fresh,state.asks b)
  event _ := none
  init := rfl
  step state msg := by
    obtain ⟨run,ask⟩ := Model.stale_suffix_preserves_new_occurrence state old fresh a b apart asks [msg]
    exact Prod.ext run ask

theorem occurrenceRefinementMixed (s : Model.SessionState) (k : Model.CardOccurrence) :
    Model.directorySlice.Tracks ((occurrenceRefinement s k).state) :=
  Model.directorySlice.tracks _ (fun _ => rfl)

theorem staleRefinementMixed (s : Model.SessionState) (old fresh : Model.CardOccurrence)
    (a b : Model.ApprovalId) (apart : fresh ≠ old) (asks : b ≠ a) :
    Model.directorySlice.Tracks ((staleRefinement s old fresh a b apart asks).state) :=
  Model.directorySlice.tracks _ (fun _ => rfl)

private def occurrenceRefinementDecoder (s : Model.SessionState) (k : Model.CardOccurrence) : Model.DecoderFor (occurrenceRefinement s k) where
  read
    | .stop j => some (.stop j)
    | .finish j v => some (.finish j v)
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all [runOp] <;> grind
  covers := by intro x; cases x <;> simp [runOp]

def occurrenceRefinementExecution (s : Model.SessionState) (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution Model.directorySlice (occurrenceRefinement s k) (occurrenceRefinementDecoder s k)) :=
  Model.protocolExecutionProjection Model.directorySlice (occurrenceRefinement s k) (occurrenceRefinementMixed s k) (occurrenceRefinementDecoder s k)

private def staleRefinementDecoder (s : Model.SessionState) (old fresh : Model.CardOccurrence)
    (a b : Model.ApprovalId) (apart : fresh ≠ old) (asks : b ≠ a) : Model.DecoderFor (staleRefinement s old fresh a b apart asks) where
  read
    | .answer j d => if j = a then some (.answer d) else none
    | .result j f vs => if j = old then some (.result f vs) else none
    | .finish j v => if j = old then some (.finish v) else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all [Model.staleOp] <;> grind
  covers := by intro x; cases x <;> simp [Model.staleOp]

def staleRefinementExecution (s : Model.SessionState) (old fresh : Model.CardOccurrence)
    (a b : Model.ApprovalId) (apart : fresh ≠ old) (asks : b ≠ a) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution Model.directorySlice (staleRefinement s old fresh a b apart asks) (staleRefinementDecoder s old fresh a b apart asks)) :=
  Model.protocolExecutionProjection Model.directorySlice (staleRefinement s old fresh a b apart asks) (staleRefinementMixed s old fresh a b apart asks) (staleRefinementDecoder s old fresh a b apart asks)

theorem occurrenceRefinementInHost (s : Model.SessionState) (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (occurrenceRefinementExecution s k)) :=
  Model.replayInHost _

theorem staleRefinementInHost (s : Model.SessionState) (old fresh : Model.CardOccurrence)
    (a b : Model.ApprovalId) (apart : fresh ≠ old) (asks : b ≠ a) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (staleRefinementExecution s old fresh a b apart asks)) :=
  Model.replayInHost _

end Unit30
