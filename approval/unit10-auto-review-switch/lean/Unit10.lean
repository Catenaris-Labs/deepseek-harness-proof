import Model
import Lean.Data.Json

open Lean

namespace Unit10

attribute [local simp] Model.putAt

inductive SwitchPreset | workspaceWrite | auto
  deriving DecidableEq

abbrev CallState := Model.SwitchCallPhase

structure ReviewTurn where
  preset : SwitchPreset
  calls : Nat → Option CallState

def ReviewTurn.record (turn : ReviewTurn) (call : Nat) (state : CallState) : ReviewTurn :=
  { turn with calls := Model.putAt turn.calls call (some state) }

def switchToAuto (turn : ReviewTurn) : ReviewTurn := { turn with preset := .auto }

def startCall (turn : ReviewTurn) (call : Nat) : ReviewTurn :=
  if turn.calls call = none then
    turn.record call (if turn.preset = .auto then .reviewPending else .ready)
  else turn

def answer (turn : ReviewTurn) (call : Nat) (allow : Bool) : ReviewTurn :=
  if turn.calls call = some .humanPending then
    turn.record call (if allow then .ready else .rejected)
  else turn

def review (turn : ReviewTurn) (call : Nat) (allow : Bool) : ReviewTurn :=
  if turn.calls call = some .reviewPending then
    turn.record call (if allow then .ready else .humanPending)
  else turn

def dispatch (turn : ReviewTurn) (call : Nat) : ReviewTurn :=
  if turn.calls call = some .ready then turn.record call .executed else turn

def cancel (turn : ReviewTurn) (call : Nat) : ReviewTurn := turn.record call .cancelled

theorem switch_preserves_all_pending_calls (turn : ReviewTurn) :
    (switchToAuto turn).calls = turn.calls := rfl

theorem only_ready_calls_can_newly_execute (turn : ReviewTurn) (call : Nat)
    (before : turn.calls call ≠ some .executed)
    (after : (dispatch turn call).calls call = some .executed) :
    turn.calls call = some .ready := by
  by_cases ready : turn.calls call = some .ready
  · exact ready
  · exact False.elim (before (by simpa [dispatch, ready] using after))

theorem original_human_approval_still_progresses (turn : ReviewTurn) (call : Nat)
    (pending : turn.calls call = some .humanPending) :
    (dispatch (answer (switchToAuto turn) call true) call).calls call = some .executed := by
  simp [dispatch, answer, switchToAuto, pending, ReviewTurn.record]

theorem new_call_waits_for_review (turn : ReviewTurn) (call : Nat) (fresh : turn.calls call = none) :
    (dispatch (startCall (switchToAuto turn) call) call).calls call = some .reviewPending := by
  simp [dispatch, startCall, switchToAuto, fresh, ReviewTurn.record]

theorem allowed_new_call_progresses (turn : ReviewTurn) (call : Nat) (fresh : turn.calls call = none) :
    (dispatch (review (startCall (switchToAuto turn) call) call true) call).calls call = some .executed := by
  simp [dispatch, review, startCall, switchToAuto, fresh, ReviewTurn.record]

theorem approval_does_not_change_other_calls (turn : ReviewTurn) (call other : Nat)
    (different : other ≠ call) (allow : Bool) :
    (answer turn call allow).calls other = turn.calls other := by
  unfold answer
  split <;> simp [ReviewTurn.record, different]

theorem late_review_cannot_reopen_cancelled_call (turn : ReviewTurn) (call : Nat) :
    (dispatch (review (cancel turn call) call true) call).calls call = some .cancelled := by
  simp [dispatch, review, cancel, ReviewTurn.record]

abbrev ReviewSwitchEvent := Model.SwitchAction

def step (t : ReviewTurn) : ReviewSwitchEvent → ReviewTurn
  | .selectAuto => switchToAuto t
  | .beginCall id => startCall t id
  | .human id allow => answer t id allow
  | .reviewer id allow => review t id allow
  | .run id => dispatch t id
  | .stopCall id => cancel t id

theorem cancelled_slot_absorbs_future_turn_events (t : ReviewTurn) (id : Nat) (events : List ReviewSwitchEvent)
    (closed : t.calls id = some .cancelled) : (events.foldl step t).calls id = some .cancelled := by
  induction events generalizing t with
  | nil => exact closed
  | cons event rest ih =>
    apply ih
    cases event with
    | selectAuto => exact closed
    | beginCall target | human target _ | reviewer target _ | run target | stopCall target =>
      by_cases same : id = target <;>
        simp_all [step, startCall, answer, review, dispatch, cancel, ReviewTurn.record] <;> split <;> simp_all

structure ReviewSwitchInput where
  switchToAuto : Bool
  holdFirstReview : Bool
  stopDuringReview : Bool
  followups : Nat
  deriving FromJson


structure ReviewSwitchOutput where
  pendingApprovalPreserved : Bool
  beforeApprovalExecuted : Bool
  heldReviewExecuted : Option Bool
  humanAnswers : List String
  reviewed : List Nat
  calls : List Model.ReviewCallResult
  deriving FromJson

def isExecuted (turn : ReviewTurn) (call : Nat) : Bool := decide (turn.calls call = some .executed)

def expectedCall (turn : ReviewTurn) (call : Nat) : Model.ReviewCallResult :=
  if turn.calls call = some .cancelled then
    ⟨false, true, some "ABORTED_BEFORE_DISPATCH"⟩
  else
    ⟨isExecuted turn call, false, none⟩

def judge (i : ReviewSwitchInput) (out : ReviewSwitchOutput) : Option String := do
  if i.holdFirstReview && !(i.switchToAuto && i.followups > 0) then
    return "holding the first review requires a subsequent Auto call"
  if i.stopDuringReview && !i.holdFirstReview then
    return "stopping during a review requires a held Auto call"
  let initial : ReviewTurn := ⟨.workspaceWrite, fun id => if id = 0 then some .humanPending else none⟩
  let pending := if i.switchToAuto then switchToAuto initial else initial
  if !out.pendingApprovalPreserved || out.beforeApprovalExecuted != isExecuted pending 0 then
    return "the original human approval did not remain pending across the preset checkpoint"
  if out.humanAnswers != ["allowed-once"] then
    return "expected exactly one human answer for the initial call"
  let answered := ([.human 0 true, .run 0] : List ReviewSwitchEvent).foldl step pending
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

inductive ReviewSwitch | first | auto | humanA | denyB | humanB | stopB
  deriving FromJson

abbrev ReviewSwitchStep := Model.ReviewWebStep (Fin 2) ReviewSwitch

instance : FromJson ReviewSwitchStep := ⟨Model.decodeReviewStep [("B", 0), ("C", 1)]⟩

private def afterStart (s : ReviewTurn) (id : Nat) := dispatch (startCall s id) id

private def webStep (s : ReviewTurn) : ReviewSwitchStep → ReviewTurn
  | .other .first => s.record 0 .humanPending
  | .other .auto => switchToAuto s
  | .other .humanA => dispatch (answer s 0 true) 0
  | .start slot => afterStart s (slot.val + 1)
  | .allow slot => dispatch (review s (slot.val + 1) true) (slot.val + 1)
  | .other .denyB => review s 1 false
  | .other .humanB => dispatch (answer s 1 true) 1
  | .other .stopB => cancel s 1

private def slotLabel : Option CallState → String
  | none => "idle" | some .humanPending => "human" | some .reviewPending => "review"
  | some .executed => "ok" | some .cancelled => "cancelled"
  | some .rejected => "rejected" | some .ready => "ready"

def traceSteps (ops : List ReviewSwitchStep) : List Json := Id.run do
  let mut s : ReviewTurn := ⟨.workspaceWrite, fun _ => none⟩
  let mut rows := #[]
  for op in ops do
    s := webStep s op
    rows := rows.push <| Json.mkObj [("preset", toJson (if s.preset = .auto then "auto" else "workspace-write")),
      ("slots", toJson ((List.range 3).map fun id => slotLabel (s.calls id))),
      ("effects", toJson ((List.range 3).map fun id => if isExecuted s id then 1 else 0))]
  return rows.toList

def browserStages (i : ReviewSwitchInput) : List Json :=
  let first : ReviewTurn := ⟨.workspaceWrite, fun k => if k = 0 then some .humanPending else none⟩
  let selected := if i.switchToAuto then switchToAuto first else first
  let answered := dispatch (answer selected 0 true) 0
  let held := startCall answered 1
  let finish := fun t k => dispatch (review (startCall t k) k true) k
  let done := if i.stopDuringReview then cancel held 1 else
    ((List.range i.followups).map (· + 1)).foldl finish answered
  let row := fun (s : ReviewTurn) => Json.mkObj [("preset",toJson (if s.preset = .auto then "auto" else "workspace-write")),
    ("card",toJson (decide (s.calls 0 = some .humanPending))),
    ("files",toJson ([0,1].map (isExecuted s))),
    ("outcomes",toJson ((List.range (i.followups+1)).filterMap fun k =>
      if isExecuted s k then some (k,"ok") else if s.calls k = some .cancelled then some (k,"ABORTED_BEFORE_DISPATCH") else none))]
  [row first,row selected] ++ (if i.holdFirstReview then [row held] else []) ++ [row done]

/-- Project the alternating human/automatic workflow to one selected call.
    The initial state includes the workspace preset before any slot is opened. -/
def watchKey (k : Nat) (e : ReviewSwitchEvent) := match e with
  | .selectAuto => some e
  | .beginCall id | .human id _ | .reviewer id _ | .run id | .stopCall id => if id = k then some e else none

def watchProjection (k : Nat) (s : ReviewTurn) : Model.WatchedCall :=
  ⟨decide (s.preset = .auto),s.calls k⟩

def watchRefinement (k : Nat) : Smh.Refinement
    (⟨⟨.workspaceWrite,fun _ => none⟩,step⟩ : Smh.Machine ReviewTurn ReviewSwitchEvent)
    Model.watchedReview where
  state := watchProjection k
  event := watchKey k
  init := rfl
  step s e := by
    cases e with
    | selectAuto => rfl
    | beginCall id | human id _ | reviewer id _ | run id | stopCall id =>
      by_cases same : id = k
      · subst id
        cases slot : s.calls k <;> simp [step,watchKey,watchProjection,Model.watchedReview,Model.watchedStep,startCall,answer,
          review,dispatch,cancel,ReviewTurn.record,slot]
        all_goals first | rfl | split <;> simp_all
      · simp [step,watchKey,watchProjection,startCall,answer,review,dispatch,cancel,
          ReviewTurn.record,same,Ne.symm same]
        all_goals first | rfl | split <;> simp_all [Ne.symm same]

def sessionField (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol {} (fun e => .signal k (Model.SurfaceOp.review e))) Model.watchedReview :=
  Model.surfaceProjection k _ Model.CallSurface.review Model.SurfaceOp.review rfl (by intros; rfl)

theorem session_matches_component (k : Model.CardOccurrence) (id : Nat) (events : List (ReviewSwitchEvent)) :
    let r := watchRefinement id
    let inputs := events.filterMap r.event
    r.state ((⟨⟨.workspaceWrite,fun _ => none⟩,step⟩ : Smh.Machine ReviewTurn _).run events) = (sessionField k).state
      ((Model.sessionProtocol {} (fun e => .signal k (.review e))).run inputs) := by
  apply Model.same_protocol_trace (watchRefinement id) (sessionField k)
  simp [sessionField,Model.surfaceProjection]

theorem sessionFieldMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks ((sessionField k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

def sessionFieldExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine Model.watchedReview :=
  Model.reviewChannel.project k

theorem watchRefinementInHost (k : Nat) :
    Model.HostSubstitution (watchRefinement k) :=
  Model.substituteInHost _

theorem sessionFieldInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionFieldExecution k)) :=
  Model.replayInHost _

end Unit10
