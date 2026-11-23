import Smh
import Model.Identifiers

/-! Shared operations on the observable boundaries of the harness. Unit models
keep their own richer states and prove the projections they use. -/
namespace Model

structure InvocationKey where
  sessionId : SessionId
  callId : ToolCallId
  deriving DecidableEq, Lean.FromJson, Lean.ToJson

inductive ApprovalSlot | a | b
  deriving DecidableEq, Lean.FromJson, Lean.ToJson

def ApprovalSlot.other : ApprovalSlot → ApprovalSlot
  | .a => .b
  | .b => .a

inductive ReviewPreset | auto | fullAccess
  deriving DecidableEq

inductive ReplyDecision | allowed | rejected | cancelled
  deriving DecidableEq, Repr, Lean.FromJson, Lean.ToJson

structure AnswerEvent where
  key : InvocationKey
  decision : ReplyDecision
  watch : List InvocationKey
  deriving Lean.FromJson

/-- Two already-pending requests may have the same call ID in different sessions.
    Only the first decision for a key settles it. -/
def approvals : Smh.Machine (InvocationKey → Option ReplyDecision) AnswerEvent where
  init := fun _ => none
  step s e := fun k => if k = e.key then (s k).or (some e.decision) else s k

def lookupGranted {α : Type} [DecidableEq α] (scope : α) (extra : List α) (path : α) : Bool :=
  decide (path = scope ∨ path ∈ extra)

def consent (parent child : Bool) := parent && child

def readShared (owner admitted : Bool) := if owner then true else admitted

def boundTo {α : Type} [DecidableEq α] (grant : Bool) (expected actual : α) :=
  grant && decide (expected = actual)

def effectiveHead {α : Type} (started declared : Option α) := started.or declared

def childId (parent : ToolCallId) (ordinal : Nat) : ToolCallId := ⟨parent.raw ++ ":ptc:" ++ toString ordinal⟩

def rootId (callId : ToolCallId) (explicitRoot : Option ToolCallId) := explicitRoot.getD callId

def occurrence (turn step : Nat) (id : ToolCallId) := (turn, step, id)

def claimInbox {α : Type} (atTurn : Bool) (steered ordinary : List α) :=
  if atTurn then (steered ++ ordinary.take 1, ordinary.drop 1) else (steered, ordinary)

/-- Start from an observed pair of waiting queues. Each claim drains all steered
    messages, plus at most one ordinary message at a turn boundary. -/
def inboxClaims {α : Type} (steered ordinary : List α) : Smh.Machine (List α × List α) Bool where
  init := (steered, ordinary)
  step queues atTurn := ([], (claimInbox atTurn queues.1 queues.2).2)

def putAt {κ α : Type} [DecidableEq κ] (entries : κ → α) (key : κ) (value : α) :=
  fun k => if k = key then value else entries k

def terminalChoice {α : Type} (pending : Bool) (current next : α) := if pending then next else current

def acceptedValue {α : Type} (allowed : Bool) (value : α) := if allowed then some value else none

def snapshotGate {α : Type} (installed visible : Bool) (value : α) :=
  acceptedValue (installed && visible) value

def scopedRows {κ α : Type} [DecidableEq κ] (owner : α → κ) (k : κ) (rows : List α) :=
  rows.filter (fun r => decide (owner r = k))

def byteWindow (offset earliest : Nat) := (max offset earliest, decide (offset < earliest))

def deliverWithin {α : Type} (cap size : Nat) (payload : α) := acceptedValue (decide (size ≤ cap)) payload

def admitCallback (count cap used bytes limit : Nat) := decide (count < cap ∧ used + bytes ≤ limit)

def firstDenied : List Bool → Option Nat
  | [] => none
  | b :: bs => if b then some 0 else (firstDenied bs).map (· + 1)

/-- The recorded name and arguments must match the result observer and,
    if a body was entered, the fields seen at body entry. -/
def auditBinding {α : Type} [DecidableEq α] (recorded : α) (body : Option α) (observer : α) : Bool :=
  decide (observer = recorded) && body.all (fun actual => decide (actual = recorded))

def executableAt {δ : Type} (lookup : String → Option δ) (validate : δ → Lean.Json → Bool)
    (name : String) (arg : Lean.Json) := (lookup name).filter (fun d => validate d arg)

def contiguousPage {α : Type} (first next : Nat) (prior more : List α) :=
  if next = first + prior.length then prior ++ more else prior

def replayClosed {σ ε : Type} (accept : σ → ε → Option σ) (initial : σ) (events : List ε) :=
  events.foldlM accept initial

def readSlot {α : Type} (files : List α) (slot : Nat) := files[slot]?

/-- Complete proposals alone enter the durable batch when a stream finishes. -/
def committedCalls {α : Type} (xs : List (α × Bool)) := (xs.filter Prod.snd).map Prod.fst

def admittedPrompt (seen valid : Bool) := seen || valid

def resumedValue {α : Type} (saved : Option α) (interrupted : α) := saved.getD interrupted

def clipBudget (limit n : Nat) := min n limit

def drainResult (done cancelled : Bool) : Option Bool := if done then some (!cancelled) else none

def missingToolResult (start : Option Nat) : String × List Nat :=
  match start with
  | none => ("notStarted", [])
  | some seq => ("unknown", [seq])

def afterRemoval (active visible : Bool) : String :=
  if !active then "cancelled" else if visible then "ran" else "unknown"

def checkedRoute (socket resource : Bool) : Option Bool :=
  if socket then some resource else none

def scopeAllows {α : Type} [BEq α] (allow : Option (List α)) (deny : List α) (name : α) :=
  (allow.map (·.contains name) |>.getD true) && !deny.contains name

def published {α : Type} (visible : α → Bool) (rows : List α) := rows.filter visible

def deliverFrom {α : Type} (remote connected : Bool) (localFile remoteFile : Option α) :=
  if remote then (if connected then remoteFile else none) else localFile

/-- A step snapshot binds dispatch to the original definition until body entry. -/
def snapshotInvalidated (pinned changed entered : Bool) := pinned && changed && !entered

inductive ChildPhase | running | stopping | aborted | completed (value : String)
  deriving DecidableEq

structure ChildNotice where
  sender : SessionId
  reason : String
  values : List String
  deriving DecidableEq, Lean.FromJson, Lean.ToJson

def finishChild (value : String) : ChildPhase → ChildPhase
  | .running => .completed value
  | .stopping => .aborted
  | closed => closed

def childNotice (session : SessionId) : ChildPhase → Option ChildNotice
  | .aborted => some ⟨session, "aborted", []⟩
  | .completed v => some ⟨session, "completed", [v]⟩
  | _ => none

end Model
