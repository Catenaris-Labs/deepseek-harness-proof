import Lean.Data.Json

open Lean
namespace Unit30

inductive Timing | draining | settled deriving FromJson, DecidableEq
inductive Phase | running | stopping | aborted | completed (value : String)
  deriving DecidableEq
structure Key where
  session : String
  turn : Nat
  callId : String
  deriving FromJson, DecidableEq

structure Slot where
  key : Key
  phase : Phase
  deriving DecidableEq

def finish (s : Slot) (source : Key) (value : String) : Slot :=
  if source ≠ s.key then s else { s with phase := match s.phase with
    | .running => .completed value
    | .stopping => .aborted
    | other => other }

def wake (s : Slot) (turn : Nat) (id : String) : Option Slot :=
  if s.phase = .aborted ∧ s.key.turn < turn then some ⟨{s.key with turn, callId := id}, .running⟩ else none

theorem stopped_body_discards_value (k : Key) (v : String) :
    finish ⟨k,.stopping⟩ k v = ⟨k,.aborted⟩ := by simp [finish]

theorem outstanding_body_blocks_new_call (k : Key) (t : Nat) :
    wake ⟨k,.stopping⟩ t k.callId = none := by simp [wake]

theorem wake_reuses_id_in_fresh_turn (k : Key) (t : Nat) (h : k.turn < t) :
    wake ⟨k,.aborted⟩ t k.callId = some ⟨{k with turn := t}, .running⟩ := by simp [wake, h]

theorem stale_return_preserves_new_slot (s : Slot) (old : Key) (v : String)
    (h : old.turn ≠ s.key.turn) : finish s old v = s := by
  have ne : old ≠ s.key := fun eq => h (congrArg Key.turn eq)
  simp [finish, ne]

structure Notice where
  sender : String
  reason : String
  values : List String
  deriving FromJson, DecidableEq, ToJson

def publish (s : Slot) : List Notice := match s.phase with
  | .aborted => [⟨s.key.session, "aborted", []⟩]
  | .completed v => [⟨s.key.session, "completed", [v]⟩]
  | _ => []

theorem stale_return_cannot_change_notice (s : Slot) (old : Key) (v : String)
    (h : old.turn ≠ s.key.turn) : publish (finish s old v) = publish s := by
  rw [stale_return_preserves_new_slot _ _ _ h]

structure Audit where
  key : Key
  failed : Bool
  code : Option String
  values : List String
  deriving FromJson, DecidableEq

/-- Visible fields of one expanded card in the selected session. -/
structure Card where
  turn : Nat
  id : String
  state : String
  cancelled : Bool
  values : List String
  deriving FromJson, DecidableEq

def cardOf (a : Audit) : Card :=
  ⟨a.key.turn, a.key.callId, if a.failed then "error" else "ok",
    a.failed && a.code == some "ABORTED", a.values⟩

abbrev Cards := Key → Option Card

def recordResult (cards : Cards) (a : Audit) : Cards :=
  fun key => if key = a.key then some (cardOf a) else cards key

theorem distinct_turns_keep_both_cards (cards : Cards) (old newResult : Audit)
    (turns : old.key.turn ≠ newResult.key.turn) :
    let shown := recordResult (recordResult cards old) newResult
    shown old.key = some (cardOf old) ∧ shown newResult.key = some (cardOf newResult) := by
  have different : old.key ≠ newResult.key := fun eq => turns (congrArg Key.turn eq)
  simp [recordResult, different]

def render (calls : List Key) (results : List Audit) : List Card :=
  calls.filterMap (results.foldl recordResult (fun _ => none))

theorem reused_call_renders_cancel_then_success (session id value : String) (t u : Nat)
    (later : t < u) :
    let a : Key := ⟨session, t, id⟩
    let b : Key := ⟨session, u, id⟩
    render [a, b] [⟨a, true, some "ABORTED", []⟩, ⟨b, false, none, [value]⟩] =
      [⟨t, id, "error", true, []⟩, ⟨u, id, "ok", false, [value]⟩] := by
  have different : (Key.mk session t id) ≠ (Key.mk session u id) :=
    fun eq => (Nat.ne_of_lt later) (congrArg Key.turn eq)
  simp [render, recordResult, cardOf, different]

structure Observation where
  oldCall : Key
  newCall : Key
  audit : List Audit
  shown : List Card
  reloaded : List Card
  modelValues : List String
  ends : List String
  diskNotices : List Notice
  modelNotices : List Notice
  order : List String
  deriving FromJson

structure Schedule where
  timing : Timing
  reuse : Bool
  deriving FromJson

inductive WakeEvent | stop | requestWake | oldReturn | oldEnd | newStart | newReturn
  deriving DecidableEq, ToJson

structure WakeState where
  slot : Slot
  requested : Bool := false
  calls : List Key
  results : List Key := []
  returned : List String := []
  notices : List Notice := []
  audit : List Audit := []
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
    match wake s.slot nextTurn (if reuse then s.slot.key.callId else "unit30-distinct") with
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
      audit := s.audit ++ [⟨done.key,false,none,notices.flatMap Notice.values⟩] }

private def phases (timing : Timing) : List (List WakeEvent) :=
  match timing with
  | .draining => [[], [.stop], [.requestWake], [.oldReturn,.oldEnd,.newStart], [.newReturn]]
  | .settled => [[], [.stop], [.oldReturn,.oldEnd], [.requestWake,.newStart], [.newReturn]]

private def replay (s : Schedule) (old : Key) (nextTurn : Nat) : List WakeState :=
  let initial : WakeState := { slot := ⟨old,.running⟩, calls := [old] }
  ((phases s.timing).scanl (fun state ops => ops.foldl (wakeEvent nextTurn s.reuse) state) initial).tail

private def fixtureStates (s : Schedule) := replay s ⟨"child",1,"unit30-reused"⟩ 2

def predict (s : Schedule) : List Notice :=
  ((fixtureStates s).getLast?).toList.flatMap WakeState.notices

def wakeSteps (s : Schedule) : List Json :=
  let keyView := fun (k : Key) => (k.turn, k.callId)
  (fixtureStates s).map fun state => Json.mkObj [
    ("calls", toJson (state.calls.map keyView)), ("results", toJson (state.results.map keyView)),
    ("returned", toJson state.returned), ("notices", toJson state.notices)]

def judge (schedule : Schedule) (o : Observation) : Option String := Id.run do
  let a := o.oldCall
  let b := o.newCall
  let some final := (replay schedule a b.turn).getLast? | return some "missing wake schedule"
  if final.calls ≠ [a,b] then return some "resumed call changed session, turn or call ID"
  let order := (phases schedule.timing).flatten.map fun e =>
    if e == .requestWake then "wake" else (toJson e).getStr?.toOption.getD ""
  if a.callId ≠ "unit30-reused" || o.order ≠ order then
    return some "invocation did not exercise the requested schedule"
  if o.audit ≠ final.audit || o.ends ≠ final.ends || o.modelValues ≠ (publish final.slot).flatMap Notice.values then
    return some "the new model input or the persisted turn results are misattributed"
  if o.diskNotices ≠ final.notices || o.modelNotices ≠ final.notices then
    return some "unexpected parent settlement count, sender, reason or result"
  let expected := render final.calls final.audit
  if o.shown ≠ expected then return some "live cards differ from the turn results"
  if o.reloaded ≠ expected then return some "reloaded cards differ from the turn results"
  return none

end Unit30
