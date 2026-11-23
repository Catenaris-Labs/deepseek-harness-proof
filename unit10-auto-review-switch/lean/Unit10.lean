import Lean.Data.Json

open Lean

namespace Unit10

inductive Preset | workspaceWrite | auto
  deriving DecidableEq

inductive CallState | humanPending | reviewPending | ready | rejected | cancelled | executed
  deriving DecidableEq

structure Turn where
  preset : Preset
  calls : Nat → Option CallState

def Turn.record (turn : Turn) (call : Nat) (state : CallState) : Turn :=
  { turn with calls := fun id => if id = call then some state else turn.calls id }

def switchToAuto (turn : Turn) : Turn := { turn with preset := .auto }

def startCall (turn : Turn) (call : Nat) : Turn :=
  if turn.calls call = none then
    turn.record call (if turn.preset = .auto then .reviewPending else .ready)
  else turn

def answer (turn : Turn) (call : Nat) (allow : Bool) : Turn :=
  if turn.calls call = some .humanPending then
    turn.record call (if allow then .ready else .rejected)
  else turn

def review (turn : Turn) (call : Nat) (allow : Bool) : Turn :=
  if turn.calls call = some .reviewPending then
    turn.record call (if allow then .ready else .humanPending)
  else turn

def dispatch (turn : Turn) (call : Nat) : Turn :=
  if turn.calls call = some .ready then turn.record call .executed else turn

def cancel (turn : Turn) (call : Nat) : Turn := turn.record call .cancelled

theorem switch_preserves_all_pending_calls (turn : Turn) :
    (switchToAuto turn).calls = turn.calls := rfl

theorem only_ready_calls_can_newly_execute (turn : Turn) (call : Nat)
    (before : turn.calls call ≠ some .executed)
    (after : (dispatch turn call).calls call = some .executed) :
    turn.calls call = some .ready := by
  by_cases ready : turn.calls call = some .ready
  · exact ready
  · exact False.elim (before (by simpa [dispatch, ready] using after))

theorem original_human_approval_still_progresses (turn : Turn) (call : Nat)
    (pending : turn.calls call = some .humanPending) :
    (dispatch (answer (switchToAuto turn) call true) call).calls call = some .executed := by
  simp [dispatch, answer, switchToAuto, pending, Turn.record]

theorem new_call_waits_for_review (turn : Turn) (call : Nat) (fresh : turn.calls call = none) :
    (dispatch (startCall (switchToAuto turn) call) call).calls call = some .reviewPending := by
  simp [dispatch, startCall, switchToAuto, fresh, Turn.record]

theorem allowed_new_call_progresses (turn : Turn) (call : Nat) (fresh : turn.calls call = none) :
    (dispatch (review (startCall (switchToAuto turn) call) call true) call).calls call = some .executed := by
  simp [dispatch, review, startCall, switchToAuto, fresh, Turn.record]

theorem approval_does_not_change_other_calls (turn : Turn) (call other : Nat)
    (different : other ≠ call) (allow : Bool) :
    (answer turn call allow).calls other = turn.calls other := by
  unfold answer
  split <;> simp [Turn.record, different]

theorem late_review_cannot_reopen_cancelled_call (turn : Turn) (call : Nat) :
    (dispatch (review (cancel turn call) call true) call).calls call = some .cancelled := by
  simp [dispatch, review, cancel, Turn.record]

inductive Event | selectAuto | beginCall (id : Nat) | human (id : Nat) (allow : Bool)
  | reviewer (id : Nat) (allow : Bool) | run (id : Nat) | stopCall (id : Nat)

def step (t : Turn) : Event → Turn
  | .selectAuto => switchToAuto t
  | .beginCall id => startCall t id
  | .human id allow => answer t id allow
  | .reviewer id allow => review t id allow
  | .run id => dispatch t id
  | .stopCall id => cancel t id

theorem cancelled_slot_absorbs_future_turn_events (t : Turn) (id : Nat) (events : List Event)
    (closed : t.calls id = some .cancelled) : (events.foldl step t).calls id = some .cancelled := by
  induction events generalizing t with
  | nil => exact closed
  | cons event rest ih =>
    apply ih
    cases event with
    | selectAuto => exact closed
    | beginCall target | human target _ | reviewer target _ | run target | stopCall target =>
      by_cases same : id = target <;>
        simp_all [step, startCall, answer, review, dispatch, cancel, Turn.record] <;> split <;> simp_all

structure Input where
  switchToAuto : Bool
  holdFirstReview : Bool
  stopDuringReview : Bool
  followups : Nat
  deriving FromJson

structure CallObservation where
  executed : Bool
  isError : Bool
  errorCode : Option String
  deriving DecidableEq, FromJson

structure Output where
  pendingApprovalPreserved : Bool
  beforeApprovalExecuted : Bool
  heldReviewExecuted : Option Bool
  humanAnswers : List String
  reviewed : List Nat
  calls : List CallObservation
  deriving FromJson

def isExecuted (turn : Turn) (call : Nat) : Bool := decide (turn.calls call = some .executed)

def expectedCall (turn : Turn) (call : Nat) : CallObservation :=
  if turn.calls call = some .cancelled then
    ⟨false, true, some "ABORTED_BEFORE_DISPATCH"⟩
  else
    ⟨isExecuted turn call, false, none⟩

def judge (i : Input) (out : Output) : Option String := do
  if i.holdFirstReview && !(i.switchToAuto && i.followups > 0) then
    return "holding the first review requires a subsequent Auto call"
  if i.stopDuringReview && !i.holdFirstReview then
    return "stopping during a review requires a held Auto call"
  let initial : Turn := ⟨.workspaceWrite, fun id => if id = 0 then some .humanPending else none⟩
  let pending := if i.switchToAuto then switchToAuto initial else initial
  if !out.pendingApprovalPreserved || out.beforeApprovalExecuted != isExecuted pending 0 then
    return "the original human approval did not remain pending across the preset checkpoint"
  if out.humanAnswers != ["allowed-once"] then
    return "expected exactly one human answer for the initial call"
  let answered := ([.human 0 true, .run 0] : List Event).foldl step pending
  let followups := (List.range (if i.stopDuringReview then 1 else i.followups)).map (· + 1)
  if out.reviewed != (if i.switchToAuto then followups else []) then
    return "reviewer did not see exactly the new Auto calls"
  let held := if i.holdFirstReview then some (isExecuted (startCall answered 1) 1) else none
  if out.heldReviewExecuted != held then
    return "the first delayed review did not gate its tool's side effect"
  let follow := fun turn call => dispatch (review (startCall turn call) call true) call
  let finished := if i.stopDuringReview then
    dispatch (review (cancel (startCall answered 1) 1) 1 true) 1
  else followups.foldl follow answered
  if out.calls != (0 :: followups).map (expectedCall finished) then
    return "at least one authorized call failed or its side effect did not occur"
  none

inductive WebOp | first | auto | humanA | callB | allowB | denyB | humanB | stopB | callC | allowC
  deriving FromJson

private def afterStart (s : Turn) (id : Nat) := dispatch (startCall s id) id

private def webStep (s : Turn) : WebOp → Turn
  | .first => s.record 0 .humanPending
  | .auto => switchToAuto s
  | .humanA => dispatch (answer s 0 true) 0
  | .callB => afterStart s 1
  | .allowB => dispatch (review s 1 true) 1
  | .denyB => review s 1 false
  | .humanB => dispatch (answer s 1 true) 1
  | .stopB => cancel s 1
  | .callC => afterStart s 2
  | .allowC => dispatch (review s 2 true) 2

private def slotLabel : Option CallState → String
  | none => "idle" | some .humanPending => "human" | some .reviewPending => "review"
  | some .executed => "ok" | some .cancelled => "cancelled"
  | some .rejected => "rejected" | some .ready => "ready"

def traceSteps (ops : List WebOp) : List Json := Id.run do
  let mut s : Turn := ⟨.workspaceWrite, fun _ => none⟩
  let mut rows := #[]
  for op in ops do
    s := webStep s op
    rows := rows.push <| Json.mkObj [("preset", toJson (if s.preset = .auto then "auto" else "workspace-write")),
      ("slots", toJson ((List.range 3).map fun id => slotLabel (s.calls id))),
      ("effects", toJson ((List.range 3).map fun id => if isExecuted s id then 1 else 0))]
  return rows.toList


def browserStages (i : Input) : List Json :=
  let first : Turn := ⟨.workspaceWrite, fun k => if k = 0 then some .humanPending else none⟩
  let selected := if i.switchToAuto then switchToAuto first else first
  let answered := dispatch (answer selected 0 true) 0
  let held := startCall answered 1
  let finish := fun t k => dispatch (review (startCall t k) k true) k
  let done := if i.stopDuringReview then cancel held 1 else
    ((List.range i.followups).map (· + 1)).foldl finish answered
  let row := fun (s : Turn) => Json.mkObj [("preset",toJson (if s.preset = .auto then "auto" else "workspace-write")),
    ("card",toJson (decide (s.calls 0 = some .humanPending))),
    ("files",toJson ([0,1].map (isExecuted s))),
    ("outcomes",toJson ((List.range (i.followups+1)).filterMap fun k =>
      if isExecuted s k then some (k,"ok") else if s.calls k = some .cancelled then some (k,"ABORTED_BEFORE_DISPATCH") else none))]
  [row first,row selected] ++ (if i.holdFirstReview then [row held] else []) ++ [row done]

end Unit10
