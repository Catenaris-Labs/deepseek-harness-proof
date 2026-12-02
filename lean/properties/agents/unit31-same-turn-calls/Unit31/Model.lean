import Model
import Lean.Data.Json

/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

open Model (LoggedCall LoggedResult LoggedToolPayload)

namespace Unit31

attribute [local simp] Model.occurrence

structure SplitScript where
  id : Model.ToolCallId
  firstTool : String
  secondTool : String
  firstArg : String
  secondArg : String
  firstValue : String
  secondStarted : Bool
  deriving FromJson

/-- Sequence numbers are symbolic positions in the model's private journal.
    The driver compares rendered values, never the Host's allocation against these numbers. -/
def scriptedPrefix (s : SplitScript) : List LoggedCall × List LoggedCall × LoggedResult :=
  let a : LoggedCall := ⟨0, 1, 1, s.id, s.firstTool, s.firstArg⟩
  let b : LoggedCall := ⟨3, 1, 2, s.id, s.secondTool, s.secondArg⟩
  let starts := [{a with seq := 1}] ++ (if s.secondStarted then [{b with seq := 4}] else [])
  ([a,b], starts, ⟨2,1,1,[1],⟨s.id,false,[s.firstValue]⟩⟩)

/-- Use the durable source edge within one session. The model-supplied ID may repeat. -/
def owner (calls : List LoggedCall) (sources : List Nat) : Option LoggedCall :=
  match sources with
  | [seq] => calls.find? (fun c => c.seq == seq)
  | _ => none

structure Card extends Model.ToolCardDisplay where
  name : Model.ToolName
  deriving FromJson, ToJson, DecidableEq

def card (c : LoggedCall) (p : LoggedToolPayload) : Card :=
  ⟨⟨c.turn, c.id, if p.failed then "error" else "ok", p.values⟩, c.name⟩

def cardsFor (calls : List LoggedCall) (results : List LoggedResult) : List Card :=
  results.filterMap (fun r => (owner calls r.sources).map (fun c => card c r.payload))

export Model (CallLogAction replayable)

/-- Reject an ambiguous assistant batch atomically, before it becomes visible history. -/
structure BatchAdmission where
  dispatch : List Model.ToolCallId
  history : List CallLogAction
  deriving DecidableEq

/-- The fork's admission (`fix-duplicate-tool-batch.diff`): a batch repeating a call ID is
rejected before dispatch and leaves the history unchanged. -/
def admit (history : List CallLogAction) (ids : List Model.ToolCallId) : BatchAdmission :=
  if ids.Nodup then ⟨ids, history ++ ids.map (fun id => ⟨true,id⟩)⟩ else ⟨[],history⟩

/-- The original's admission (`2e39e70`, `packages/core/tools` batch dispatch): every
declared call is advertised and dispatched, repeated IDs included. -/
def admitOriginal (history : List CallLogAction) (ids : List Model.ToolCallId) : BatchAdmission :=
  ⟨ids, history ++ ids.map (fun id => ⟨true,id⟩)⟩

/-- Observable writer/reader boundary for a batch; calls are advertised together and
    tool results can settle in any permutation of dispatch order. -/
def advertiseId (id : Model.ToolCallId) : CallLogAction := ⟨true, id⟩

def settleId (id : Model.ToolCallId) : CallLogAction := ⟨false, id⟩

def stepKey (turn step : Nat) (id : Model.ToolCallId) := Model.occurrence turn step id

/-- A per-session chat index. A result updates only its own step and call ID. -/
def writeResult (before : Nat × Nat × Model.ToolCallId → Option LoggedToolPayload) (r : LoggedResult) :=
  fun key => if key = stepKey r.turn r.step r.payload.id then some r.payload else before key

def chatCards (calls : List LoggedCall) (results : List LoggedResult) : List Card :=
  let index := results.foldl writeResult (fun _ => none)
  calls.filterMap (fun c => (index (stepKey c.turn c.step c.id)).map (card c))

/-- Slot projection within a single session. Original chat nodes are anchored
    at the first occurrence of an ID but receive the latest result for it. -/
def slotProjection {κ : Type} [DecidableEq κ] (callKey : LoggedCall → κ) (resKey : LoggedResult → κ)
    (calls : List LoggedCall) (results : List LoggedResult) : List (Nat × Nat × LoggedToolPayload) :=
  (calls.eraseDupsBy (fun a b => decide (callKey a = callKey b))).filterMap fun c =>
    (results.findSomeRev? (fun r => if resKey r = callKey c then some r.payload else none)).map
      (fun p => (c.turn, c.step, p))

structure Rejection where
  attempts : List (List Model.ToolCallId)
  advertised : List Model.ToolCallId
  dispatched : List Model.ToolCallId
  results : List Model.ToolCallId
  terminal : String
  readable : Bool
  deriving FromJson

def judgeRejection (ids : List Model.ToolCallId) (o : Rejection) : Option String := Id.run do
  if ids.Nodup then return some "fixture must contain a repeated ID"
  let plan := admit [] ids
  if o.attempts ≠ [ids] then return some "rejected attempt evidence"
  if o.advertised ≠ plan.history.map Model.CallLogAction.id || o.dispatched ≠ plan.dispatch || !o.results.isEmpty then
    return some "rejected batch reached history or execution"
  if o.terminal ≠ "INVALID_RESPONSE" || !o.readable then return some "rejection not durably readable"
  return none

inductive Surface | runtime | formatRule | readback | live | reload deriving FromJson

structure CallBatchScenario where
  reuse : Bool
  splitSteps : Bool
  surface : Surface
  deriving FromJson

structure CallBatchObservation where
  calls : List LoggedCall
  audit : List LoggedResult
  model : List LoggedToolPayload
  shown : List Card
  actions : List CallLogAction
  readable : Bool
  reloaded : List Card
  deriving FromJson

def judge (s : CallBatchScenario) (o : CallBatchObservation) : Option String := Id.run do
  let [a,b] := o.calls | return some "call count"
  let [r,t] := o.audit | return some "result count"
  let idA := "unit31-first"
  let idB := if s.reuse then idA else "unit31-second"
  let first : LoggedToolPayload := ⟨⟨idA⟩,false,["RESULT_ALPHA"]⟩
  let second : LoggedToolPayload := ⟨⟨idB⟩,true,["RESULT_BETA"]⟩
  if a.id ≠ ⟨idA⟩ || b.id ≠ ⟨idB⟩ || a.name ≠ "unit31_probe" || b.name ≠ a.name
    || a.arg ≠ "ARG_ALPHA" || b.arg ≠ "ARG_BETA" || a.turn ≠ b.turn
    || b.step ≠ (if s.splitSteps then a.step + 1 else a.step) || a.seq ≥ b.seq then
    return some "wrong call identity or placement"
  if owner o.calls r.sources ≠ some a || owner o.calls t.sources ≠ some b
    || r.turn ≠ a.turn || t.turn ≠ b.turn || r.step ≠ a.step || t.step ≠ b.step
    || r.seq ≤ a.seq || t.seq ≤ b.seq || t.seq ≤ r.seq || r.payload ≠ first || t.payload ≠ second then
    return some "durable result attribution"
  if o.model ≠ [first,second] then return some "model result attribution"
  let actions : List CallLogAction := if s.splitSteps then [⟨true,a.id⟩,⟨false,a.id⟩,⟨true,b.id⟩,⟨false,b.id⟩]
    else [⟨true,a.id⟩,⟨true,b.id⟩,⟨false,a.id⟩,⟨false,b.id⟩]
  if o.actions ≠ actions then return some "advertisement and settlement order"
  let expected := cardsFor o.calls o.audit
  if (s.splitSteps || !s.reuse) && chatCards o.calls o.audit ≠ expected then return some "step key lost a result"
  match s.surface with
  | .runtime => return none
  | .formatRule => return if replayable [] o.actions = o.readable then none else some "v4 outstanding call IDs"
  | .readback => return if o.readable then none else some "durable history unreadable"
  | .live => return if o.shown = expected then none else some "live cards"
  | .reload => return if o.reloaded = expected then none else some "reloaded cards"

inductive BatchEvent | declare (id : Model.ToolCallId) | endStream | endTurn | reload

structure BatchState where
  streamed : List Model.ToolCallId := []
  attempts : List (List Model.ToolCallId) := []
  admission : BatchAdmission := ⟨[], []⟩
  ended : Bool := false

def batchEvent (s : BatchState) : BatchEvent → BatchState
  | .declare id => { s with streamed := s.streamed ++ [id] }
  | .endStream =>
    let admission := admit s.admission.history s.streamed
    { s with admission, attempts := if s.streamed.Nodup then s.attempts else s.attempts ++ [s.streamed] }
  | .endTurn => { s with ended := !s.attempts.isEmpty }
  | .reload => s

/-- Project the rejection path at the same boundaries as the Web fixture. -/
def rejectedBatchSteps (ids : List Model.ToolCallId) : List Json :=
  if ids.Nodup then [] else
    let ops := ids.map BatchEvent.declare ++ [.endStream, .endTurn, .reload]
    ((ops.scanl batchEvent {}).tail).map fun s => Json.mkObj [
      ("streamed", toJson s.streamed), ("attempts", toJson s.attempts),
      ("prepares", toJson s.admission.dispatch), ("bodies", toJson s.admission.dispatch),
      ("advertised", toJson (s.admission.history.map Model.CallLogAction.id)), ("results", toJson ([] : List String)),
      ("ends", toJson (if s.ended then ["INVALID_RESPONSE"] else []))]

inductive RecoveryAction | barrier | kill | coldRead | adopt | refresh
  deriving FromJson

structure RecoveryScript where
  script : SplitScript
  ops : List RecoveryAction
  deriving FromJson

/-- Whether the repair is durable and whether the reader sees it. Passive opening repairs
    the reader's view. Adoption makes it durable; killing a process alone cannot synthesize
    a durable tool result. -/
structure RepairView where
  durable : Bool
  visible : Bool
  deriving DecidableEq

def recoveryStep (st : RepairView) : RecoveryAction → RepairView
  | .coldRead => { st with visible := true }
  | .adopt => { st with durable := st.visible }
  | .kill => { st with visible := st.durable }
  | _ => st

def recoverySteps (i : RecoveryScript) : List Json := Id.run do
  let s := i.script
  let (_, starts, _) := scriptedPrefix s
  let mut st : RepairView := ⟨false, false⟩
  let mut frames := []
  for op in i.ops do
    st := recoveryStep st op
    let durable := st.durable
    let visible := st.visible
    let codes := fun (repaired : Bool) => [""] ++
      (if repaired then [if s.secondStarted then "TOOL_OUTCOME_UNKNOWN" else "TOOL_NOT_STARTED"] else [])
    frames := frames ++ [Json.mkObj [("durable", toJson (codes durable)), ("view", toJson (codes visible)),
      ("ends", toJson (if visible then ["interrupted"] else [])),
      ("effects", toJson (starts.map LoggedCall.arg)), ("requests", toJson ([[], [s.id]] : List (List Model.ToolCallId)))]]
  return frames

def occurrenceOf (c : LoggedCall) : Model.CardOccurrence := ⟨c.turn, c.step, c.id⟩

/-- The reference reader stores an outstanding set as a duplicate-free list.
    A malformed prefix has no continuation that can repair its first invalid edge. -/
def readEdge (pending : List Model.ToolCallId) (e : CallLogAction) : Option (List Model.ToolCallId) :=
  if e.advertise then
    if e.id ∈ pending then none else some (e.id :: pending)
  else if e.id ∈ pending then some (pending.erase e.id) else none

/-- A prefix carries its outstanding IDs, even when the prefix itself is not yet
    readable as a complete batch. The invalid prefix is an absorbing state. -/
def pendingAfter (history : List CallLogAction) := history.foldlM readEdge []

end Unit31
