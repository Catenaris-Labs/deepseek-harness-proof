import Model.ServiceLaws

namespace Model

/-- Session operations outside this list preserve the entire service state,
    even when a batch is rejected or a registration is missing. -/
theorem session_services_step (s : SessionState) (e : SessionOp) :
    (sessionStep s e).services = match e with
      | .commandWrite k id root path bs => if permittedWrite s k id root path then
          serviceStep (liveOccurrence s) s.services (.store (commandFile root path) (some bs)) else s.services
      | .service op => serviceStep (liveOccurrence s) s.services op
      | .stop k => stopService s.services k
      | .restart => restartServices s.services
      | _ => s.services := by
  cases e <;> simp [sessionStep,admitSessionBatch,dispatchSession,insertRun,updateRun] <;>
    split <;> rfl

def portsEvent : SessionOp → Option (List Nat)
  | .service (.policy ports _) => some ports
  | _ => none

theorem ports_after_event (s : SessionState) (e : SessionOp) :
    (sessionStep s e).services.ports = (portsEvent e).getD s.services.ports := by
  rw [session_services_step]
  cases e <;> try rfl
  case commandWrite => dsimp only; split <;> rfl
  case service op =>
    cases op <;> simp [portsEvent,serviceStep] <;> repeat' first | split | rfl

inductive RunnerChange | launch (op : LaunchOp) | restart

/-- Decode with the pre-event call slot. The runner has its own lifetime:
    a cold restart resets its stage even for a retired occurrence. -/
def runnerChange (k : CardOccurrence) (s : SessionState) : SessionOp → Option RunnerChange
  | .service (.launch j op) => if j = k && liveOccurrence s k then some (.launch op) else none
  | .stop j => if j = k then some (.launch .cancel) else none
  | .restart => some .restart
  | _ => none

def runnerStep (stage : LaunchStage) : Option RunnerChange → LaunchStage
  | some (.launch op) => (launchStages false).step stage op
  | some .restart => .idle
  | none => stage

theorem runner_after_event (s : SessionState) (k : CardOccurrence) (e : SessionOp) :
    (sessionStep s e).services.launch k = runnerStep (s.services.launch k) (runnerChange k s e) := by
  rw [session_services_step]
  cases e <;> try rfl
  case commandWrite => dsimp only; split <;> rfl
  case stop j => by_cases h : k = j <;> simp [stopService,putAt,runnerChange,runnerStep,h,Ne.symm]
  case service op =>
    cases op <;> try rfl
    case launch j act =>
      by_cases h : k = j
      · subst j; cases active : liveOccurrence s k <;> simp [serviceStep,runnerChange,runnerStep,putAt,active]
      · cases active : liveOccurrence s j <;> simp [serviceStep,runnerChange,runnerStep,putAt,h,Ne.symm h,active]
    case connect => simp [serviceStep]; repeat' first | split | rfl

/-- Independent runner fold agrees with the session field on every mixed
    trace. Only the decoder reads liveness; it never reads the runner stage. -/
theorem runner_after_trace (s : SessionState) (k : CardOccurrence) (es : List SessionOp) :
    (sessionMachine.runFrom s es).services.launch k =
      (sessionMachine.replayFrom (runnerChange k) s es).foldl runnerStep (s.services.launch k) := by
  induction es generalizing s with
  | nil => rfl
  | cons e rest ih =>
    change (sessionMachine.runFrom (sessionStep s e) rest).services.launch k = _
    rw [ih]
    simp [Smh.Machine.replayFrom,sessionMachine,runner_after_event]

theorem undeclared_launch_is_idle (k : CardOccurrence) :
    (sessionMachine.run [.service (.launch k .begin)]).services.launch k = .idle ∧
    runnerChange k {} (.service (.launch k .begin)) = none := by
  simp [sessionMachine,Smh.Machine.run,Smh.Machine.runFrom,sessionStep,serviceStep,liveOccurrence,runnerChange]

/-- A stopped declared occurrence remains retired over arbitrary Host operations.
    None of its subsequent execution signals can be admitted, including after
    allocation of the same public ID to a different occurrence. -/
theorem retired_surface_refuses (h : SessionId → SessionState) (sid : SessionId)
    (k : CardOccurrence) (r : RunSlot) (present : (h sid).runs k = some r) (suffix : List RoutedOp)
    (child : ToolCallId) (name : String) (token : Nat) (consent : GateEvent Nat)
    (reservation : ReservationOp) (peer : String) (reply : ApprovalId) :
    let s := (hostJournal.runFrom h (⟨sid,.stop k⟩ :: suffix)) sid
    ∀ op ∈ [SurfaceOp.ptcEnter child name token,.grantLevel consent,.reservation reservation,
             .peerReply peer reply true true],
      (sessionStep s (.signal k op)).surfaces k = s.surfaces k ∧
      (sessionStep s (.signal k op)).asks = s.asks := by
  have closedAtStop : ClosedOccurrence ((hostJournal.step h ⟨sid,.stop k⟩) sid) k := by
    simpa [hostJournal,putAt] using stopped_declared_slot (h sid) k r present
  obtain ⟨row,seen,ended⟩ := closed_after_suffix _ sid k closedAtStop suffix
  intro s op mem
  change s.runs k = some row at seen
  have closed : liveOccurrence s k = false := by simp [liveOccurrence,seen,ended,beq_iff_eq]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> simp [sessionStep,eligiblePeer,closed,putAt]


/-- Token history is scoped to a live occurrence. Cleanup removes the live
    chain, while inputs from other occurrences leave it untouched. -/
inductive TokenChange | enter (token : Nat) | clear
def tokenChange (k : CardOccurrence) (s : SessionState) : SessionOp → Option TokenChange
  | .signal j (.ptcEnter _ _ t) => if k = j && liveOccurrence s k then some (.enter t) else none
  | .stop j => if k = j then some .clear else none
  | .restart => some .clear
  | _ => none

def applyToken (tokens : List Nat) : Option TokenChange → List Nat
  | some (.enter t) => t :: tokens
  | some .clear => []
  | none => tokens

theorem tokens_after_event (s : SessionState) (k : CardOccurrence) (e : SessionOp) :
    ((sessionStep s e).surfaces k).tokens = applyToken (s.surfaces k).tokens (tokenChange k s e) := by
  cases e <;> try rfl
  case signal j op =>
    by_cases h : k = j
    · subst j
      cases live : liveOccurrence s k <;> cases op <;>
        simp [sessionStep,putAt,surfaceStep,tokenChange,applyToken,live,eligiblePeer] <;>
        (split <;> simp_all)
    · cases op <;> simp [sessionStep,putAt,tokenChange,applyToken,h]
  case stop j => by_cases h : k = j <;> simp [sessionStep,putAt,tokenChange,applyToken,closeSurface,h]
  all_goals simp [sessionStep,admitSessionBatch,tokenChange,applyToken,insertRun] <;> split <;> rfl

theorem tokens_after_trace (s : SessionState) (k : CardOccurrence) (es : List SessionOp) :
    ((sessionMachine.runFrom s es).surfaces k).tokens =
      (sessionMachine.replayFrom (tokenChange k) s es).foldl applyToken (s.surfaces k).tokens := by
  induction es generalizing s with
  | nil => rfl
  | cons e rest ih =>
    change ((sessionMachine.runFrom (sessionStep s e) rest).surfaces k).tokens = _
    rw [ih]
    simp [Smh.Machine.replayFrom,sessionMachine,tokens_after_event]

theorem stopped_ptc_entry_has_no_token (k : CardOccurrence) (head : CallHead) (n : Nat) :
    ((sessionMachine.run [.declare k head,.stop k,.signal k (.ptcEnter k.callId head.name n)]).surfaces k).tokens = [] := by
  simp [sessionMachine,Smh.Machine.run,Smh.Machine.runFrom,sessionStep,liveOccurrence,updateRun,
    insertRun,putAt,RunSlot.stop,closeSurface]

/-- Deploy an arbitrary consent path, capacity and aggregate byte limit for each occurrence.
    Declaration, stop, restart and the gateway all use the ordinary Host transition. -/
def configuredHost (policy : SessionId → CardOccurrence → CallPolicy) : Smh.Machine (SessionId → SessionState) RoutedOp :=
  ⟨fun sid => {surfaces := fun k => {policy := policy sid k}},hostJournal.step⟩

theorem accepted_peer_reply_closes_ask (s : SessionState) (k : CardOccurrence) (peer : String) (id : ApprovalId)
    (eligible : eligiblePeer s k peer id = true) :
    let next := sessionStep s (.signal k (.peerReply peer id true true))
    next.asks id = some ⟨k,some .allowed⟩ ∧
    (next.surfaces k).peerReceipts = (peer,id) :: (s.surfaces k).peerReceipts ∧
    sessionStep next (.signal k (.peerReply peer id true true)) = next := by
  dsimp only
  refine ⟨?_,?_,rejected_signal_stutters _ _ _ ?_⟩
  · simp [sessionStep,eligible,putAt]
  · simp [sessionStep,eligible,surfaceStep,putAt]
  · simp only [acceptsSignal,Bool.true_and]
    unfold eligiblePeer
    simp [sessionStep,eligible,putAt]

theorem foreign_ask_is_ignored (s : SessionState) (k other : CardOccurrence) (id : ApprovalId)
    (peer : String) (pending : s.asks id = some ⟨other,none⟩) (apart : other ≠ k) :
    sessionStep s (.signal k (.peerReply peer id true true)) = s :=
  rejected_signal_stutters _ _ _ (by simp [eligiblePeer,pending,apart])

/-- A historical journal row can arrive after retirement. It must address
    the same occurrence and agree with its durable result before it is indexed. -/
theorem first_durable_row_is_retained (s : SessionState) (k : CardOccurrence) (r : LoggedResult)
    (accepted : acceptsSignal s k (.durableResult r) = true) :
    ((sessionStep s (.signal k (.durableResult r))).surfaces k).savedResult =
      (s.surfaces k).savedResult.or (some r) := by
  simp only [sessionStep,putAt,applySignal,accepted,surfaceStep,↓reduceIte]


/-- Run the peer, consent, reservation and durable-result boundaries on a
    non-default deployment, with actual declaration/stop/restart events. -/
theorem configured_surface_regression :
    let sid : SessionId := ⟨"session"⟩
    let k : CardOccurrence := ⟨1,2,⟨"same"⟩⟩
    let sibling := {k with step := 3}
    let ask : ApprovalId := ⟨"approve"⟩
    let head : CallHead := ⟨"sample",""⟩
    let row : LoggedResult := ⟨8,1,2,[7],⟨k.callId,false,["value"]⟩⟩
    let initial := (configuredHost (fun _ _ => ⟨[3,5,8],2,5,"issuer"⟩)).init sid
    let run := sessionMachine.runFrom initial [.declare k head,.declare sibling head,.ask k ask,
      .signal sibling (.peerReply "issuer" ask true true),.signal k (.peerReply "other" ask true true),
      .signal k (.peerReply "issuer" ask false true),.signal k (.peerReply "issuer" ask true false)]
    let allowed := sessionMachine.runFrom run [.signal k (.peerReply "issuer" ask true true),
      .signal k (.peerReply "issuer" ask true true),.signal k (.grantLevel (.answer 3 true)),
      .signal k (.grantLevel (.answer 5 true)),.signal k (.grantLevel .perform)]
    let entered := sessionMachine.runFrom allowed [.signal k (.grantLevel (.answer 8 true)),
      .signal k (.grantLevel .perform),.signal k (.reservation (.enter 1 2)),
      .signal k (.reservation (.enter 2 4)),.signal k (.reservation (.enter 2 3)),
      .signal k (.reservation (.enter 3 0)),.signal k (.ptcEnter k.callId "" 7)]
    let completed := sessionMachine.runFrom entered [.result k false ["value"],
      .signal sibling (.durableResult row),.signal k (.durableResult {row with payload := ⟨k.callId,false,["old"]⟩}),
      .signal k (.durableResult row)]
    let cold := sessionMachine.runFrom completed [.restart,.signal k (.ptcEnter k.callId "" 8),
      .signal k (.reservation (.enter 4 1)),.signal k (.grantLevel .perform),
      .signal k (.peerReply "issuer" ask true true)]
    run.asks ask = some ⟨k,none⟩ ∧ (run.surfaces k).peerReceipts = [] ∧
      allowed.asks ask = some ⟨k,some .allowed⟩ ∧ (allowed.surfaces k).consent = .waiting [8] ∧
      (entered.surfaces k).consent = .performed ∧ (entered.surfaces k).reservations = [(2,3),(1,2)] ∧
      (entered.surfaces k).tokens = [7] ∧ (cold.surfaces k).tokens = [] ∧ (cold.surfaces k).reservations = [] ∧
      (cold.surfaces k).consent = .denied ∧ (cold.surfaces k).peerReceipts = [("issuer",ask)] ∧
      (cold.surfaces k).savedResult = some row ∧ (cold.surfaces sibling).savedResult = none := by decide

end Model
