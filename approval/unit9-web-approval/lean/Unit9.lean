import Model
import Lean.Data.Json

open Lean

namespace Unit9


inductive WebCallPhase | idle | pending | allowed | rejected | executed
  deriving DecidableEq

structure ApprovalPanel where
  online : Bool := true
  status : Model.ApprovalSlot → WebCallPhase := fun _ => .idle

def ApprovalPanel.update (s : ApprovalPanel) (call : Model.ApprovalSlot) (next : WebCallPhase) : ApprovalPanel :=
  { s with status := fun current => if current = call then next else s.status current }

def ask (s : ApprovalPanel) (call : Model.ApprovalSlot) : ApprovalPanel :=
  if s.status call = .idle then s.update call .pending else s

def actionable (s : ApprovalPanel) (call : Model.ApprovalSlot) : Prop := s.online = true ∧ s.status call = .pending

instance (s : ApprovalPanel) (call : Model.ApprovalSlot) : Decidable (actionable s call) := by
  unfold actionable
  infer_instance

def answer (s : ApprovalPanel) (call : Model.ApprovalSlot) (allow : Bool) : ApprovalPanel :=
  if actionable s call then s.update call (if allow then .allowed else .rejected) else s

def dispatch (s : ApprovalPanel) (call : Model.ApprovalSlot) : ApprovalPanel :=
  if s.status call = .allowed then s.update call .executed else s

def disconnect (s : ApprovalPanel) : ApprovalPanel := { s with online := false }
def reconnect (s : ApprovalPanel) : ApprovalPanel := { s with online := true }

theorem answer_is_local (s : ApprovalPanel) (selected other : Model.ApprovalSlot) (allow : Bool) (different : other ≠ selected) :
    (answer s selected allow).status other = s.status other := by
  unfold answer
  split <;> simp [ApprovalPanel.update, different]

theorem offline_cannot_decide (s : ApprovalPanel) (call : Model.ApprovalSlot) (allow : Bool) :
    answer (disconnect s) call allow = disconnect s := by
  simp [answer, actionable, disconnect]

theorem reconnect_preserves_every_request (s : ApprovalPanel) :
    (reconnect (disconnect s)).status = s.status := rfl

theorem pending_request_actionable_again (s : ApprovalPanel) (call : Model.ApprovalSlot) (pending : s.status call = .pending) :
    actionable (reconnect (disconnect s)) call := by
  simp [actionable, reconnect, disconnect, pending]

theorem no_new_execution_without_approval (s : ApprovalPanel) (call : Model.ApprovalSlot)
    (before : s.status call ≠ .executed) (ran : (dispatch s call).status call = .executed) :
    s.status call = .allowed := by
  by_cases allowed : s.status call = .allowed
  · exact allowed
  · exact False.elim (before (by simpa [dispatch, allowed] using ran))

theorem approval_can_progress (s : ApprovalPanel) (call : Model.ApprovalSlot) (ready : actionable s call) :
    (dispatch (answer s call true) call).status call = .executed := by
  simp [dispatch, answer, ready, ApprovalPanel.update]

theorem settled_cannot_be_answered_twice (s : ApprovalPanel) (call : Model.ApprovalSlot) (allow : Bool)
    (settled : s.status call ≠ .pending) : answer s call allow = s := by
  simp [answer, actionable, settled]

/-- A composer may show one member of the queue at a time. A stable online
checkpoint with a pending request must offer a reply for a real pending call. -/
def visibleFits (s : ApprovalPanel) : List Model.ApprovalSlot → Bool
  | [] => ![Model.ApprovalSlot.a, .b].any (fun call => decide (actionable s call))
  | calls => decide calls.Nodup && calls.all (fun call => decide (actionable s call))

theorem pending_cannot_be_hidden (s : ApprovalPanel) (call : Model.ApprovalSlot) (ready : actionable s call) :
    visibleFits s [] = false := by
  cases call <;> simp [visibleFits, ready]

theorem shown_request_is_actionable (s : ApprovalPanel) (visible : List Model.ApprovalSlot) (call : Model.ApprovalSlot)
    (fits : visibleFits s visible = true) (shown : call ∈ visible) : actionable s call := by
  cases visible with
  | nil => simp at shown
  | cons head tail =>
    simp only [visibleFits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at fits
    exact fits.2 call shown

structure CallObservation where
  asks : Nat
  decisions : List Model.ApprovalOutcomeText
  ran : Bool
  deriving DecidableEq, FromJson, ToJson

def observe : WebCallPhase → CallObservation
  | .idle => ⟨0, [], false⟩
  | .pending => ⟨1, [], false⟩
  | .allowed => ⟨1, ["allowed-once"], false⟩
  | .rejected => ⟨1, ["rejected"], false⟩
  | .executed => ⟨1, ["allowed-once"], true⟩

structure ApprovalPanelSnapshot extends Model.ApprovalPair CallObservation where
  visible : List Model.ApprovalSlot
  deriving FromJson

def agrees (s : ApprovalPanel) (out : ApprovalPanelSnapshot) : Bool :=
  decide (out.a = observe (s.status .a) ∧ out.b = observe (s.status .b)) && visibleFits s out.visible

inductive ApprovalPanelEvent | request (c : Model.ApprovalSlot) | reply (c : Model.ApprovalSlot) (allow : Bool)
  | run (c : Model.ApprovalSlot) | offline | online

def step (s : ApprovalPanel) : ApprovalPanelEvent → ApprovalPanel
  | .request c => ask s c
  | .reply c allow => answer s c allow
  | .run c => dispatch s c
  | .offline => disconnect s
  | .online => reconnect s

theorem rejected_request_stays_closed (s : ApprovalPanel) (c : Model.ApprovalSlot) (events : List ApprovalPanelEvent)
    (rejected : s.status c = .rejected) : (events.foldl step s).status c = .rejected := by
  induction events generalizing s with
  | nil => exact rejected
  | cons event rest ih =>
    apply ih
    cases event with
    | offline | online => exact rejected
    | request target | run target =>
      by_cases same : c = target <;> simp_all [step, ask, dispatch, ApprovalPanel.update] <;> split <;> simp_all
    | reply target allow =>
      by_cases same : c = target <;> simp_all [step, answer, actionable, ApprovalPanel.update] <;> split <;> simp_all

structure WebApprovalInput where
  parallel : Bool
  reconnects : Bool
  first : Model.ApprovalSlot
  secondAllowed : Bool
  deriving FromJson

structure WebApprovalOutput where
  first : ApprovalPanelSnapshot
  second : ApprovalPanelSnapshot
  final : ApprovalPanelSnapshot
  deriving FromJson

def judge (i : WebApprovalInput) (out : WebApprovalOutput) : Option String :=
  let first := ask {} .a
  let waiting := if i.parallel then ask first .b else first
  let ready := if i.reconnects then ([.offline, .online] : List ApprovalPanelEvent).foldl step waiting else waiting
  if !agrees ready out.first then some "initial requests, effects or actionable composer do not match"
  else if !out.first.visible.contains i.first then some "answered request was not visible"
  else
    let after := dispatch (answer ready i.first true) i.first
    let remaining := if i.parallel then after else ask after .b
    let done := dispatch (answer remaining i.first.other i.secondAllowed) i.first.other
    if !agrees remaining out.second then some "the first decision affected an unrelated call or failed to run its own"
    else if !out.second.visible.contains i.first.other then some "the remaining request was not actionable"
    else if !agrees done out.final then some "the final audit, filesystem effects or composer do not match"
    else none

/-- A wire trace drives the Gateway through one owner connection at a time. -/
inductive ApprovalWireEvent | askA | askB | allowA | allowB | denyA | denyB | down | up
  deriving FromJson

def ApprovalWireEvent.event : ApprovalWireEvent → ApprovalPanelEvent
  | .askA => .request .a | .askB => .request .b
  | .allowA => .reply .a true | .allowB => .reply .b true
  | .denyA => .reply .a false | .denyB => .reply .b false
  | .down => .offline | .up => .online

def traceSteps (ops : List ApprovalWireEvent) : List Json := Id.run do
  let mut s : ApprovalPanel := {}
  let mut rows := #[]
  for op in ops do
    s := step s op.event
    let calls := [Model.ApprovalSlot.a, .b]
    let decisions := calls.map fun c => (observe (s.status c)).decisions
    rows := rows.push <| Json.mkObj [("online", toJson s.online),
      ("pending", toJson (calls.filter (fun c => s.status c = .pending)).length),
      ("answerable", toJson (calls.map fun c => decide (actionable s c))),
      ("decisions", toJson decisions)]
  return rows.toList

structure ComposerInput where
  delivered : List Model.ApprovalSlot
  parallel : Bool
  secondAllowed : Bool
  deriving FromJson

/-- An approval has equal precedence with the other approvals. The last
    published pending interaction wins that tie in the session composer. -/
def composer (i : ComposerInput) : List Json := Id.run do
  let pending := i.delivered.foldl ask {}
  let some first := i.delivered.getLast? | return []
  let left := dispatch (answer pending first true) first
  let next := if i.parallel then left else ask left first.other
  let done := dispatch (answer next first.other i.secondAllowed) first.other
  let row := fun (s : ApprovalPanel) (visible : List Model.ApprovalSlot) => Json.mkObj
    [("a", toJson (observe (s.status .a))), ("b", toJson (observe (s.status .b))), ("visible", toJson visible)]
  return [row pending [first], row next [first.other], row done []]

def gatePhase : WebCallPhase → Model.GatePhase
  | .idle => .idle | .pending => .pending | .allowed => .allowed
  | .rejected => .rejected | .executed => .executed

def selectedEvent (k : Model.ApprovalSlot) : ApprovalPanelEvent → Option Model.PanelOp
  | .offline => some (.connection false)
  | .online => some (.connection true)
  | .request id => if id = k then some .ask else none
  | .reply id v => if id = k then some (.reply v) else none
  | .run id => if id = k then some .dispatch else none

/-- A window's connection affects all slots; sibling requests never settle this slot. -/
def panelRefinement (k : Model.ApprovalSlot) : Smh.Refinement
    (⟨{},step⟩ : Smh.Machine ApprovalPanel ApprovalPanelEvent) Model.approvalWindow where
  state s := (s.online,gatePhase (s.status k))
  event := selectedEvent k
  init := rfl
  step s e := by
    cases e with
    | offline | online => rfl
    | request id | run id | reply id _ =>
      by_cases h : id = k
      · subst id
        try rename_i allow; cases allow
        all_goals cases phase : s.status k <;> cases live : s.online <;>
          simp [step, selectedEvent, ask, dispatch, answer, actionable, ApprovalPanel.update,
            gatePhase, Model.approvalWindow, phase, live] <;> split <;> rfl
      · simp [step, selectedEvent, ask, dispatch, answer, actionable, h]
        all_goals split <;> simp [ApprovalPanel.update, Ne.symm h]

def sessionField (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol {} (fun e => .signal k (Model.SurfaceOp.panel e))) Model.approvalWindow :=
  Model.surfaceProjection k _ Model.CallSurface.panel Model.SurfaceOp.panel rfl (by intros; rfl)

theorem session_matches_component (k : Model.CardOccurrence) (slot : Model.ApprovalSlot) (events : List (ApprovalPanelEvent)) :
    let r := panelRefinement slot
    let inputs := events.filterMap r.event
    r.state ((⟨{},step⟩ : Smh.Machine ApprovalPanel _).run events) = (sessionField k).state
      ((Model.sessionProtocol {} (fun e => .signal k (.panel e))).run inputs) := by
  apply Model.same_protocol_trace (panelRefinement slot) (sessionField k)
  simp [sessionField,Model.surfaceProjection]

theorem sessionFieldMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks ((sessionField k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

def sessionFieldExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine Model.approvalWindow :=
  Model.panelChannel.project k

theorem panelRefinementInHost (k : Model.ApprovalSlot) :
    Model.HostSubstitution (panelRefinement k) :=
  Model.substituteInHost _

theorem sessionFieldInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionFieldExecution k)) :=
  Model.replayInHost _

def panelInput (slot : Model.ApprovalSlot) : Model.PanelOp → ApprovalPanelEvent
  | .connection true => .online
  | .connection false => .offline
  | .ask => .request slot
  | .reply allow => .reply slot allow
  | .dispatch => .run slot

theorem panelRefinementNative (slot : Model.ApprovalSlot) (k : Model.CardOccurrence) :
    Model.NativeAgreement (panelRefinement slot) (sessionFieldExecution k)
      (fun op => ((sessionFieldExecution k).event op).map (panelInput slot)) :=
  Model.nativeBySection _ _ _ (by
    intro e
    cases e <;> try simp [panelRefinement,panelInput,selectedEvent]
    case connection online => cases online <;> rfl)

end Unit9
