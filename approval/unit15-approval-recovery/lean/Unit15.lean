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

end Unit15
