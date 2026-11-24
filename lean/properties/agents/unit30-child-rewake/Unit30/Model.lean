import Model
import Lean.Data.Json


/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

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

def publish (s : ChildRun) : List Model.ChildNotice := match s.phase with
  | .aborted => [⟨s.key.session, "aborted", []⟩]
  | .completed v => [⟨s.key.session, "completed", [v]⟩]
  | _ => []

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

def render (calls : List TurnCallKey) (results : List ChildAudit) : List CancellationCard :=
  calls.filterMap (results.foldl recordResult (fun _ => none))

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

end Unit30
