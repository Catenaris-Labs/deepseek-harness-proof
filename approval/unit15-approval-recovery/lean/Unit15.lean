import Model
import Lean.Data.Json

open Lean

namespace Unit15

inductive Choice | allow | deny
  deriving DecidableEq, FromJson, ToJson

inductive BrowserWindow | left | right
  deriving DecidableEq

inductive RequestSlot | first | second
  deriving DecidableEq

inductive ApprovalPhase | pending | settled (choice : Choice)
  deriving DecidableEq

structure PendingRequest where
  phase : ApprovalPhase := .pending
  audit : List Choice := []
  deriving DecidableEq

structure Host where
  first : PendingRequest := {}
  second : PendingRequest := {}
  generation : BrowserWindow → Option Nat := fun _ => none

def setGeneration (host : Host) (window : BrowserWindow) (generation : Option Nat) : Host :=
  { host with generation := fun w => if w = window then generation else host.generation w }

def get (host : Host) : RequestSlot → PendingRequest
  | .first => host.first
  | .second => host.second

def close (request : PendingRequest) (choice : Choice) : PendingRequest :=
  match request.phase with
  | .pending => ⟨.settled choice, request.audit ++ [choice]⟩
  | .settled _ => request

/-- The gateway receives a reply carrying the pending event identity and the
current delivery generation of the browser context that received it. -/
def answer (host : Host) (slot : RequestSlot) (window : BrowserWindow) (generation : Nat)
    (choice : Choice) : Host :=
  if host.generation window = some generation then
    match slot with
    | .first => { host with first := close host.first choice }
    | .second => { host with second := close host.second choice }
  else host

def visible (host : Host) (slot : RequestSlot) (window : BrowserWindow) : Prop :=
  (get host slot).phase = .pending ∧ (host.generation window).isSome = true

theorem recovery_preserves_audit (host : Host) (slot : RequestSlot) (window : BrowserWindow)
    (generation : Option Nat) :
    get (setGeneration host window generation) slot = get host slot := by
  cases slot <;> rfl

theorem reconnect_replays_pending (host : Host) (slot : RequestSlot) (window : BrowserWindow)
    (generation : Nat) (pending : (get host slot).phase = .pending) :
    visible (setGeneration host window (some generation)) slot window := by
  refine ⟨(recovery_preserves_audit host slot window (some generation)).symm ▸ pending, ?_⟩
  simp [setGeneration]

theorem reconnect_cannot_replay_settled (host : Host) (slot : RequestSlot) (window : BrowserWindow)
    (generation : Nat) (choice : Choice) (settled : (get host slot).phase = .settled choice) :
    ¬ visible (setGeneration host window (some generation)) slot window := by
  simp [visible, recovery_preserves_audit, settled]

theorem stale_generation_has_no_effect (host : Host) (slot : RequestSlot) (window : BrowserWindow)
    (generation : Nat) (choice : Choice) (stale : host.generation window ≠ some generation) :
    answer host slot window generation choice = host := by
  simp [answer, stale]

theorem reply_cannot_settle_other_approval (host : Host) (slot other : RequestSlot) (window : BrowserWindow)
    (generation : Nat) (choice : Choice) (different : other ≠ slot) :
    get (answer host slot window generation choice) other = get host other := by
  cases slot <;> cases other <;> simp_all [answer, get] <;>
    split <;> rfl

theorem first_reply_wins (request : PendingRequest) (winner loser : Choice)
    (pending : request.phase = .pending) :
    close (close request winner) loser = close request winner := by
  simp [close, pending]

theorem duplicate_or_lost_receipt_retry_is_inert (request : PendingRequest) (choice : Choice) :
    close (close request choice) choice = close request choice := by
  cases h : request.phase <;> simp [close, h]

def consistent (request : PendingRequest) : Prop :=
  request.audit = match request.phase with
    | .pending => []
    | .settled choice => [choice]

theorem close_preserves_single_settlement (request : PendingRequest) (choice : Choice)
    (valid : consistent request) : consistent (close request choice) := by
  cases h : request.phase <;> simp_all [close, consistent]

theorem arbitrary_replies_settle_at_most_once (choices : List Choice) (request : PendingRequest)
    (valid : consistent request) : (choices.foldl close request).audit.length ≤ 1 := by
  induction choices generalizing request with
  | nil =>
    cases h : request.phase <;> simp_all [consistent]
  | cons choice remaining ih =>
    exact ih (close request choice) (close_preserves_single_settlement request choice valid)

def runs (request : PendingRequest) : Bool := request.phase == .settled .allow

theorem denied_does_not_execute (request : PendingRequest) (pending : request.phase = .pending) :
    runs (close request .deny) = false := by
  simp [runs, close, pending]

inductive ApprovalReconnectScenario | refresh | allowFirst | denyFirst | lostReceipt
  deriving DecidableEq, FromJson

inductive LateReceipt | noOp | retired
  deriving DecidableEq, FromJson

structure Snapshot where
  firstAudit : List Choice
  secondAudit : List Choice
  firstWrites : Nat
  secondWrites : Nat
  deriving DecidableEq, FromJson, ToJson

def snapshot (first second : PendingRequest) : Snapshot :=
  ⟨first.audit, second.audit, if runs first then 1 else 0, if runs second then 1 else 0⟩

structure ApprovalReconnectOutput where
  initial : Snapshot
  pendingViews : Nat
  heldAnswers : Nat
  afterFirst : Snapshot
  afterLate : Snapshot
  final : Snapshot
  lostReceipt : Bool
  lateReceipt : Option LateReceipt
  staleReplayAbsent : Bool
  deriving FromJson

private def browserStates (scenario : ApprovalReconnectScenario) := Id.run do
  let rightOpened := scenario = .allowFirst ∨ scenario = .denyFirst
  let leftGeneration := if scenario = .refresh then 2 else 1
  let host := setGeneration ({} : Host) .left (some leftGeneration)
  let host := if rightOpened then setGeneration host .right (some 1) else host
  let winner := if scenario = .denyFirst then Choice.deny else Choice.allow
  let first := answer host .first .left leftGeneration winner
  let late :=
    if rightOpened then answer first .first .right 1 (if winner = .allow then .deny else .allow)
    else if scenario = .lostReceipt then
      answer (setGeneration first .left (some (leftGeneration + 1))) .first .left leftGeneration winner
    else first
  let finalGeneration := if scenario = .lostReceipt then leftGeneration + 2 else leftGeneration
  let last := answer (setGeneration late .left (some finalGeneration)) .second .left finalGeneration .allow
  return (host, first, late, last)

def windowSnapshots (scenario : ApprovalReconnectScenario) : List Snapshot :=
  let (host, first, late, last) := browserStates scenario
  [host, host, host, first, late, last].map fun s => snapshot s.first s.second

def judge (scenario : ApprovalReconnectScenario) (out : ApprovalReconnectOutput) : Option String := do
  let rightOpened := scenario = .allowFirst ∨ scenario = .denyFirst
  let (host, first, late, last) := browserStates scenario
  if out.initial != snapshot host.first host.second ||
      out.pendingViews != (if rightOpened then 2 else 1) ||
      out.heldAnswers != (if rightOpened then 2 else 1) then
    return "the pending approval was not shown or the requested browser overlap was absent"
  if out.afterFirst != snapshot first.first first.second then
    return "the first delivered answer did not settle exactly its own request"
  if out.afterLate != snapshot late.first late.second then
    return "the late answer changed a settled or unrelated approval"
  let expectedReceipt := if rightOpened then some LateReceipt.noOp
    else if scenario = .lostReceipt then some LateReceipt.retired else none
  if out.lateReceipt != expectedReceipt then
    return "the late answer did not exercise the expected live or retired delivery"
  if out.final != snapshot last.first last.second then
    return "final audit or file effects did not match the two approval decisions"
  if out.lostReceipt != decide (scenario = .lostReceipt) || !out.staleReplayAbsent then
    return "the receipt-loss boundary or absence of stale replay was not confirmed"
  none

deriving instance FromJson for BrowserWindow
deriving instance FromJson for RequestSlot

inductive Command | connect | disconnect | save | deliver deriving FromJson
structure WindowCommand where
  cmd : Command
  window : BrowserWindow
  slot : Option RequestSlot := none
  choice : Option Choice := none
  deriving FromJson

private structure Envelope where
  generation : Nat
  slot : RequestSlot
  choice : Choice

/-- Each window may keep the exact envelope prepared before a refresh or
before its sibling wins. Both Host requests are initially pending. -/
def traceSteps (ops : List WindowCommand) : List Json := Id.run do
  let mut host : Host := {}
  let mut next := 1
  let mut saved : BrowserWindow → Option Envelope := fun _ => none
  let mut rows := #[]
  for op in ops do
    let w := op.window
    let mut receipt : Option String := none
    match op.cmd with
    | .connect =>
      host := setGeneration host w (some next)
      next := next + 1
    | .disconnect => host := setGeneration host w none
    | .save =>
      if let (some gen, some slot, some choice) := (host.generation w, op.slot, op.choice) then
        let prev := saved
        saved := fun k => if k = w then some ⟨gen, slot, choice⟩ else prev k
    | .deliver =>
      if let some e := saved w then
        receipt := some (if host.generation w = some e.generation then "ok" else "gateway/internal")
        host := answer host e.slot w e.generation e.choice
    let slots := [RequestSlot.first, .second]
    let windows := [BrowserWindow.left, .right]
    let decisions := slots.map fun k => (get host k).audit.map fun c =>
      if c = .allow then "allowed-once" else "rejected"
    rows := rows.push <| Json.mkObj [("receipt", toJson receipt), ("decisions", toJson decisions),
      ("pending", toJson (slots.filter fun k => (get host k).phase = .pending).length),
      ("visible", toJson (windows.map fun win => slots.map fun k =>
        decide ((get host k).phase = .pending) && (host.generation win).isSome))]
  return rows.toList

/-- Only the first decision appends to the request audit. -/
def sharedRefinement (r : PendingRequest) : Smh.FnRefinement
    (fun choice => Model.terminalChoice (decide (r.phase = .pending)) r.audit (r.audit ++ [choice])) (fun choice => (close r choice).audit) where
  input := id
  output := id
  agrees := by
    intro x
    cases r with | mk p a => cases p <;> rfl

/-- Applies to replies already delivered by the active browser generation. -/
def firstReplyRefinement : Smh.Refinement
    (⟨{},close⟩ : Smh.Machine PendingRequest Choice) (Model.firstDecision (α := Choice) none) where
  state r := match r.phase with | .pending => none | .settled c => some c
  event := some
  init := rfl
  step r c := by obtain ⟨phase,audit⟩ := r; cases phase <;> rfl

/-- Open/refresh/close changes the issuing connection generation; other windows
    cannot replace this window's generation. Settling either request preserves it. -/
inductive WindowTraffic | mount (w : BrowserWindow) (g : Option Nat)
  | respond (slot : RequestSlot) (w : BrowserWindow) (g : Nat) (c : Choice)

def trafficStep (h : Host) : WindowTraffic → Host
  | .mount w g => setGeneration h w g | .respond slot w g c => answer h slot w g c

def generationRefinement (watched : BrowserWindow) : Smh.Refinement
    (⟨{},trafficStep⟩ : Smh.Machine Host WindowTraffic) (Model.currentValue (none : Option Nat)) where
  state h := h.generation watched
  event | .mount w g => if watched = w then some g else none | .respond .. => none
  init := rfl
  step h e := by
    cases e with
    | mount w g => by_cases hw : watched = w <;> simp [trafficStep,setGeneration,Model.currentValue,hw]
    | respond slot w g c =>
      by_cases ok : h.generation w = some g <;> cases slot <;> simp [trafficStep,answer,ok]

def sessionTrace (id : Model.ApprovalId) : Smh.Refinement Model.observedSession
    (Model.firstDecision (α := Choice) none) :=
  Model.observeUnit (firstReplyRefinement) fun
    | .answer a .allowed => if a = id then some .allow else none
    | .answer a .rejected => if a = id then some .deny else none
    | _ => none

def windowReconnect (k : Model.CardOccurrence) (id : Model.ApprovalId) : Smh.Refinement Model.observedSession
    Model.approvalWindow :=
  Model.observeSession _ fun
    | .ask j a => if j = k ∧ a = id then some .ask else none
    | .answer a d => if a = id then some (.reply (d == .allowed)) else none
    | .start j _ => if j = k then some .dispatch else none
    | .signal j .disconnected => if j = k then some (.connection false) else none
    | .signal j .reconnected => if j = k then some (.connection true) else none
    | _ => none

def sessionWindow (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol {} (fun e => .signal k (.panel e)))
    Model.approvalWindow where
  state s := (s.surfaces k).panel
  event := some
  init := rfl
  step s e := by
    simp [Model.sessionProtocol,Model.sessionStep,Model.surfaceStep,Model.putAt]

theorem sessionWindowMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks ((sessionWindow k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

def sessionWindowExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine Model.approvalWindow :=
  Model.panelChannel.project k

theorem firstReplyRefinementInHost :
    Model.HostSubstitution (firstReplyRefinement) :=
  Model.substituteInHost _

theorem generationRefinementInHost (watched : BrowserWindow) :
    Model.HostSubstitution (generationRefinement watched) :=
  Model.substituteInHost _

theorem sessionWindowInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionWindowExecution k)) :=
  Model.replayInHost _

/-- The gateway supplies mount generations; the durable approval records a
    decision only when the current window replies to its pending request. -/
def windowPort (w : BrowserWindow) (slot : RequestSlot) (k : Model.CardOccurrence) (a : Model.ApprovalId) :
    Model.ComponentPort (Option Nat) WindowTraffic where
  lifetime := .process
  receive _ _ := []
  publish s generation
    | .respond n origin g c =>
      if w = origin ∧ slot = n ∧ generation = some g ∧ s.asks a = some ⟨k,none⟩
      then some (.answer a (if c = .allow then .allowed else .rejected)) else none
    | .mount .. => none

theorem refresh_rejects_stale_generation (s : Model.SessionState) (a : Model.ApprovalId)
    (k : Model.CardOccurrence) (old fresh : Nat) (apart : old ≠ fresh) (pending : s.asks a = some ⟨k,none⟩) :
    let advance := Model.installedStep (Model.currentValue (none : Option Nat)) id
      (windowPort .left .first k a) (generationRefinement .left).event
    let mounted := advance (s,some old) (.component (.mount .left (some fresh)))
    (advance mounted (.component (.respond .first .left old .allow))).1 = s ∧
      (advance mounted (.component (.respond .first .left fresh .allow))).1.asks a =
        some ⟨k,some .allowed⟩ := by
  simp [Model.installedStep,Model.portTransition,windowPort,Model.ComponentLifetime.admits,Model.ComponentLifetime.discard,
    Model.currentValue,Smh.Machine.runFrom,generationRefinement,pending,Ne.symm apart,Model.sessionStep,Model.putAt]

/-- A native journal alone cannot recover the mounted generation: distinct
    explicit gateway events have equal journal states and unequal public views. -/
theorem mount_generation_not_in_journal (s : Model.SessionState) (a : Model.ApprovalId)
    (k : Model.CardOccurrence) (i j : Nat) (apart : i ≠ j) :
    let mount := fun g => Model.installedStep (Model.currentValue (none : Option Nat)) id
      (windowPort .left .first k a) (generationRefinement .left).event (s,none) (.component (.mount .left (some g)))
    (mount i).1 = (mount j).1 ∧ (mount i).2 ≠ (mount j).2 := by
  simp [Model.installedStep,Model.portTransition,windowPort,Model.ComponentLifetime.admits,Model.ComponentLifetime.discard,
    Model.currentValue,Smh.Machine.runFrom,generationRefinement,apart]

end Unit15
