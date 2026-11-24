import Model
import Lean.Data.Json

/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Unit39

attribute [local simp] Model.resumedValue

/-- Byte framing of valid, uncompressed JSONL event records following a
    separately parsed header. The scanner commits only at LF, including when
    EOF is exactly after a syntactically complete JSON value without LF. -/
structure Cursor where
  seen : Nat := 0
  committed : Nat := 0
  records : Nat := 0
  deriving ToJson, DecidableEq

def byteStep (s : Cursor) (byte : Nat) : Cursor :=
  let next := s.seen + 1
  if byte = 10 then ⟨next, next, s.records + 1⟩ else {s with seen := next}

def scanChunks (chunks : List (List Nat)) : Cursor :=
  chunks.foldl (fun s chunk => chunk.foldl byteStep s) {}

inductive Record (α : Type) where
  | complete (value : α)
  | fragment

/-- Logical records after decoding, including complete lines in a partial frame. -/
def prefixRows : List (Record α) → List α
  | [] | .fragment :: _ => []
  | .complete a :: rest => a :: prefixRows rest

inductive RecoveredOutcome where | unknown | success
  deriving DecidableEq, FromJson

structure Stored where
  callId : Model.ToolCallId
  source : Model.JournalSeq
  outcome : RecoveredOutcome
  deriving DecidableEq, FromJson

def recover (id : Model.ToolCallId) (seq : Nat) (saved : Option Stored) : Stored :=
  Model.resumedValue saved ⟨id,seq,.unknown⟩

/-- For an operation whose policy asks on every invocation, only the grant for
    the new request can authorize execution. -/
def mayRun (current : Model.ApprovalId) (grants : List Model.ApprovalId) := grants.contains current

/-- The durable result slot is obtained by decoding the complete prefix for
    this call. A torn tail cannot supply a later successful result. -/
def recoverRows (id : Model.ToolCallId) (source : Model.JournalSeq) (rows : List (Record Stored)) :=
  recover id source ((prefixRows rows).find? (fun r => r.callId == id && r.source == source))

structure TornResultTrace where
  oldId : Model.ToolCallId
  seq : Model.JournalSeq
  saved : Option Stored
  passive : Stored
  persisted : Stored
  lastBoot : Stored
  oldGrant : Model.ApprovalId
  freshAsk : Model.ApprovalId
  decisions : List Model.ApprovalOutcomeText
  beforeWake : Nat
  beforeAnswer : Nat
  executions : List String
  sawUnknown : Bool
  deriving FromJson

def judge (mode : String) (t : TornResultTrace) : Option String := Id.run do
  if !["allow","deny","preserve"].contains mode then return some "mode"
  let known := mode == "preserve"
  if t.oldId != ⟨"u39-old"⟩ || t.saved != (if known then some ⟨t.oldId,t.seq,.success⟩ else none) then return some "boundary"
  let rows := t.saved.toList.map Record.complete ++ [Record.fragment]
  let r := recoverRows t.oldId t.seq rows
  if [t.passive,t.persisted,t.lastBoot] != [r,r,r] then return some "wrong recovery"
  if t.beforeWake != 1 || t.beforeAnswer != 1 then return some "premature execution"
  if t.oldGrant.raw.isEmpty || t.sawUnknown == known then return some "model history"
  if known then
    if !t.freshAsk.raw.isEmpty || t.decisions != ["allowed-once"] then return some "unexpected proposal"
  else if t.freshAsk.raw.isEmpty || mayRun t.freshAsk [t.oldGrant] then return some "inherited grant"
  else if t.decisions != ["allowed-once", if mode == "allow" then "allowed-once" else "rejected"] then return some "decision"
  if t.executions != (if mode == "allow" then ["u39-old","u39-new"] else ["u39-old"]) then return some "wrong effects"
  return none

def lifecycle (mode : String) : List Json := Id.run do
  let keep := mode == "preserve"
  let retained := if keep then some (Stored.mk ⟨"u39-old"⟩ 0 .success) else none
  let old := recover ⟨"u39-old"⟩ 0 retained
  let saved := if old.outcome == .success then "success" else "unknown"
  let frame := fun (out : List String) (asks grants effects : List String) =>
    Json.mkObj [("old",toJson out),("asks",toJson asks),("decisions",toJson grants),("effects",toJson effects)]
  let root := ["u39-old"]
  let granted := ["allowed-once"]
  let pending := frame [] root [] []
  let ran := frame [] root granted root
  let cut := frame (if keep then ["success"] else []) root granted root
  let restored := frame [saved] root granted root
  let requests := root ++ (if keep then [] else ["u39-new"])
  let reviewed := frame [saved] requests granted root
  let done_ := frame [saved] requests (granted ++ (if keep then [] else [if mode == "allow" then "allowed-once" else "rejected"]))
    (root ++ (if mode == "allow" then ["u39-new"] else []))
  return [pending,ran,cut,restored,restored] ++ (if keep then [] else [reviewed]) ++ [done_,done_]

/-- A terminated malformed line is different from an incomplete final line.
In recoverable mode a later turn/end makes the earlier corruption conclusive. -/
inductive PhysicalLine | start | message | malformed | turnEnd | eofFragment
  deriving FromJson, DecidableEq

structure PhysicalInput where
  strict : Bool
  lines : List PhysicalLine
  deriving FromJson

inductive ScannerState | reading (count : Nat) | damaged (count : Nat) | refused (count : Nat)
  deriving DecidableEq

def scanLine (strict : Bool) (s : ScannerState) (line : PhysicalLine) : ScannerState :=
  match s, line with
  | .reading n, .malformed => if strict then .refused n else .damaged n
  | .reading n, .eofFragment => .reading n
  | .reading n, _ => .reading (n + 1)
  | .damaged n, .turnEnd => .refused n
  | _, _ => s

def physicalPrefix (i : PhysicalInput) : List (Bool × Nat) := Id.run do
  let mut state := ScannerState.reading 0
  let mut frames := #[]
  for line in i.lines do
    state := scanLine i.strict state line
    match state with
    | .reading n | .damaged n => frames := frames.push (false, n)
    | .refused n =>
      frames := frames.push (true, n)
      break
  return frames.toList

def nativeInput (k : Model.CardOccurrence) : Model.SessionOp → Option (List Nat)
  | .signal j (.journalBytes bs) => if k = j then some (bs.map UInt8.toNat) else none
  | _ => none

end Unit39
