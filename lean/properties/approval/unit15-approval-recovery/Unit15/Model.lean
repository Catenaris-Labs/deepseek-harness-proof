import Model
import Lean.Data.Json


/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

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

def runs (request : PendingRequest) : Bool := request.phase == .settled .allow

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

/-- Open/refresh/close changes the issuing connection generation; other windows
    cannot replace this window's generation. Settling either request preserves it. -/
inductive WindowTraffic | mount (w : BrowserWindow) (g : Option Nat)
  | respond (slot : RequestSlot) (w : BrowserWindow) (g : Nat) (c : Choice)

def trafficStep (h : Host) : WindowTraffic → Host
  | .mount w g => setGeneration h w g | .respond slot w g c => answer h slot w g c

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

end Unit15
