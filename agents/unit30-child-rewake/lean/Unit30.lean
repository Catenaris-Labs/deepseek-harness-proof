import Model
import Lean.Data.Json

open Lean
namespace Unit30

inductive Timing | draining | settled deriving FromJson, DecidableEq
structure TurnCallKey where
  session : Model.SessionId
  turn : Model.TurnNumber
  callId : Model.ToolCallId
  deriving FromJson, DecidableEq

structure ChildRun where
  key : TurnCallKey
  phase : Model.ChildPhase
  deriving DecidableEq

def finish (s : ChildRun) (source : TurnCallKey) (value : String) : ChildRun :=
  if source ≠ s.key then s else { s with phase := match s.phase with
    | .running => .completed value
    | .stopping => .aborted
    | other => other }

def wake (s : ChildRun) (turn : Nat) (id : Model.ToolCallId) : Option ChildRun :=
  if s.phase = .aborted ∧ s.key.turn < turn then some ⟨{s.key with turn, callId := id}, .running⟩ else none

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


def publish (s : ChildRun) : List Model.ChildNotice := match s.phase with
  | .aborted => [⟨s.key.session, "aborted", []⟩]
  | .completed v => [⟨s.key.session, "completed", [v]⟩]
  | _ => []

theorem stale_return_cannot_change_notice (s : ChildRun) (old : TurnCallKey) (v : String)
    (h : old.turn ≠ s.key.turn) : publish (finish s old v) = publish s := by
  rw [stale_return_preserves_new_slot _ _ _ h]

abbrev ChildAudit := Model.ToolAudit TurnCallKey

/-- Visible fields of one expanded card in the selected session. -/
structure CancellationCard extends Model.ToolCardDisplay where
  cancelled : Bool
  deriving FromJson, DecidableEq

def cardOf (a : ChildAudit) : CancellationCard :=
  ⟨⟨a.key.turn, a.key.callId, if a.failed then "error" else "ok", a.values⟩,
    a.failed && a.code == some "ABORTED"⟩

abbrev Cards := TurnCallKey → Option CancellationCard

def recordResult (cards : Cards) (a : ChildAudit) : Cards :=
  fun key => if key = a.key then some (cardOf a) else cards key

theorem distinct_turns_keep_both_cards (cards : Cards) (old newResult : ChildAudit)
    (turns : old.key.turn ≠ newResult.key.turn) :
    let shown := recordResult (recordResult cards old) newResult
    shown old.key = some (cardOf old) ∧ shown newResult.key = some (cardOf newResult) := by
  have different : old.key ≠ newResult.key := fun eq => turns (congrArg TurnCallKey.turn eq)
  simp [recordResult, different]

def render (calls : List TurnCallKey) (results : List ChildAudit) : List CancellationCard :=
  calls.filterMap (results.foldl recordResult (fun _ => none))

theorem reused_call_renders_cancel_then_success (session : Model.SessionId) (id : Model.ToolCallId) (value : String) (t u : Nat)
    (later : t < u) :
    let a : TurnCallKey := ⟨session, t, id⟩
    let b : TurnCallKey := ⟨session, u, id⟩
    render [a, b] [⟨a, true, some "ABORTED", []⟩, ⟨b, false, none, [value]⟩] =
      [⟨⟨t, id, "error", []⟩, true⟩, ⟨⟨u, id, "ok", [value]⟩, false⟩] := by
  have different : (TurnCallKey.mk session t id) ≠ (TurnCallKey.mk session u id) :=
    fun eq => (Nat.ne_of_lt later) (congrArg TurnCallKey.turn eq)
  simp [render, recordResult, cardOf, different]

structure ChildWakeObservation where
  oldCall : TurnCallKey
  newCall : TurnCallKey
  audit : List ChildAudit
  shown : List CancellationCard
  reloaded : List CancellationCard
  modelValues : List String
  ends : List String
  diskNotices : List Model.ChildNotice
  modelNotices : List Model.ChildNotice
  order : List String
  deriving FromJson

structure WakeSchedule where
  timing : Timing
  reuse : Bool
  deriving FromJson

inductive WakeEvent | stop | requestWake | oldReturn | oldEnd | newStart | newReturn
  deriving DecidableEq, ToJson

structure WakeState where
  slot : ChildRun
  requested : Bool := false
  calls : List TurnCallKey
  results : List TurnCallKey := []
  returned : List String := []
  notices : List Model.ChildNotice := []
  audit : List ChildAudit := []
  ends : List String := []

def wakeEvent (nextTurn : Nat) (reuse : Bool) (s : WakeState) : WakeEvent → WakeState
  | .stop => { s with slot.phase := .stopping }
  | .requestWake => { s with requested := true }
  | .oldReturn =>
    let closed := finish s.slot s.slot.key "OLD_LATE_VALUE"
    { s with slot := closed, returned := s.returned ++ ["OLD_LATE_VALUE"] }
  | .oldEnd =>
    { s with
      results := s.results ++ [s.slot.key]
      ends := s.ends ++ ["aborted"]
      notices := if s.requested then s.notices else s.notices ++ publish s.slot
      audit := s.audit ++ [⟨s.slot.key,true,some "ABORTED",[]⟩] }
  | .newStart =>
    match wake s.slot nextTurn (if reuse then s.slot.key.callId else ⟨"unit30-distinct"⟩) with
    | some fresh => if s.requested then { s with slot := fresh, calls := s.calls ++ [fresh.key] } else s
    | none => s
  | .newReturn =>
    let done := finish s.slot s.slot.key "NEW_GOOD_VALUE"
    let notices := publish done
    { s with
      slot := done
      results := s.results ++ [done.key]
      ends := s.ends ++ ["completed"]
      returned := s.returned ++ ["NEW_GOOD_VALUE"]
      notices := s.notices ++ notices
      audit := s.audit ++ [⟨done.key,false,none,notices.flatMap Model.ChildNotice.values⟩] }

private def phases (timing : Timing) : List (List WakeEvent) :=
  match timing with
  | .draining => [[], [.stop], [.requestWake], [.oldReturn,.oldEnd,.newStart], [.newReturn]]
  | .settled => [[], [.stop], [.oldReturn,.oldEnd], [.requestWake,.newStart], [.newReturn]]

private def replay (s : WakeSchedule) (old : TurnCallKey) (nextTurn : Nat) : List WakeState :=
  let initial : WakeState := { slot := ⟨old,.running⟩, calls := [old] }
  ((phases s.timing).scanl (fun state ops => ops.foldl (wakeEvent nextTurn s.reuse) state) initial).tail

private def fixtureStates (s : WakeSchedule) := replay s ⟨⟨"child"⟩,1,⟨"unit30-reused"⟩⟩ 2

def predict (s : WakeSchedule) : List Model.ChildNotice :=
  ((fixtureStates s).getLast?).toList.flatMap WakeState.notices

def wakeSteps (s : WakeSchedule) : List Json :=
  let keyView := fun (k : TurnCallKey) => (k.turn, k.callId)
  (fixtureStates s).map fun state => Json.mkObj [
    ("calls", toJson (state.calls.map keyView)), ("results", toJson (state.results.map keyView)),
    ("returned", toJson state.returned), ("notices", toJson state.notices)]

def judge (schedule : WakeSchedule) (o : ChildWakeObservation) : Option String := Id.run do
  let a := o.oldCall
  let b := o.newCall
  let some final := (replay schedule a b.turn).getLast? | return some "missing wake schedule"
  if final.calls ≠ [a,b] then return some "resumed call changed session, turn or call ID"
  let order := (phases schedule.timing).flatten.map fun e =>
    if e == .requestWake then "wake" else (toJson e).getStr?.toOption.getD ""
  if a.callId ≠ ⟨"unit30-reused"⟩ || o.order ≠ order then
    return some "invocation did not exercise the requested schedule"
  if o.audit ≠ final.audit || o.ends ≠ final.ends || o.modelValues ≠ (publish final.slot).flatMap Model.ChildNotice.values then
    return some "the new model input or the persisted turn results are misattributed"
  if o.diskNotices ≠ final.notices || o.modelNotices ≠ final.notices then
    return some "unexpected parent settlement count, sender, reason or result"
  let expected := render final.calls final.audit
  if o.shown ≠ expected then return some "live cards differ from the turn results"
  if o.reloaded ≠ expected then return some "reloaded cards differ from the turn results"
  return none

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

/-- Observe one turn/step across stops, finishes, and re-use of the public ID.
    The old single-slot wake model is recovered when a fresh position is chosen. -/
inductive RunEvent | stop (k : Model.CardOccurrence) | finish (k : Model.CardOccurrence) (v : String)
def runOp : RunEvent → Model.SessionOp
  | .stop k => .stop k
  | .finish k v => .finish k v

def slotMachine (start : Option Model.ChildPhase) : Smh.Machine (Option Model.ChildPhase) (Option String) where
  init := start
  step p e := p.map fun phase => match e with
    | none => Model.stopChild phase
    | some v => Model.finishChild v phase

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
