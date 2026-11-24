import Model
import Lean.Data.Json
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

theorem chunk_boundaries_do_not_change_cursor (chunks : List (List Nat)) (start : Cursor) :
    chunks.foldl (fun s chunk => chunk.foldl byteStep s) start = chunks.flatten.foldl byteStep start := by
  induction chunks generalizing start with
  | nil => rfl
  | cons chunk rest ih => simp [List.foldl_append, ih]

theorem unterminated_bytes_cannot_commit (tail : List Nat) (start : Cursor) (fragment : 10 ∉ tail) :
    (tail.foldl byteStep start).committed = start.committed ∧
    (tail.foldl byteStep start).records = start.records := by
  induction tail generalizing start with
  | nil => exact ⟨rfl, rfl⟩
  | cons byte rest ih =>
    have different : byte ≠ 10 := fun eq => fragment (by simp [eq])
    have clean : 10 ∉ rest := fun h => fragment (List.mem_cons_of_mem _ h)
    simpa [byteStep, different] using ih (byteStep start byte) clean

inductive Record (α : Type) where
  | complete (value : α)
  | fragment

/-- Logical records after decoding, including complete lines in a partial frame. -/
def prefixRows : List (Record α) → List α
  | [] | .fragment :: _ => []
  | .complete a :: rest => a :: prefixRows rest

theorem torn_tail (xs : List α) (rest : List (Record α)) :
    prefixRows (xs.map Record.complete ++ .fragment :: rest) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa [prefixRows] using ih

inductive RecoveredOutcome where | unknown | success
  deriving DecidableEq, FromJson
structure Stored where
  callId : Model.ToolCallId
  source : Model.JournalSeq
  outcome : RecoveredOutcome
  deriving DecidableEq, FromJson

def recover (id : Model.ToolCallId) (seq : Nat) (saved : Option Stored) : Stored :=
  Model.resumedValue saved ⟨id,seq,.unknown⟩

theorem missing_result_is_unknown (id : Model.ToolCallId) (seq : Nat) :
    recover id seq none = ⟨id,seq,.unknown⟩ := rfl
theorem complete_result_preserved (id : Model.ToolCallId) (seq : Nat) (saved : Stored) :
    recover id seq (some saved) = saved := rfl
theorem recover_twice (id : Model.ToolCallId) (seq : Nat) (s : Option Stored) :
    recover id seq (some (recover id seq s)) = recover id seq s := rfl

/-- For an operation whose policy asks on every invocation, only the grant for
    the new request can authorize execution. -/
def mayRun (current : Model.ApprovalId) (grants : List Model.ApprovalId) := grants.contains current
theorem old_grant_does_not_authorize (old fresh : Model.ApprovalId) (h : fresh ≠ old) :
    mayRun fresh [old] = false := by simp [mayRun, h]
theorem fresh_grant_authorizes (fresh : Model.ApprovalId) (gs : List Model.ApprovalId) :
    mayRun fresh (fresh :: gs) = true := by simp [mayRun]

/-- The durable result slot is obtained by decoding the complete prefix for
    this call. A torn tail cannot supply a later successful result. -/
def recoverRows (id : Model.ToolCallId) (source : Model.JournalSeq) (rows : List (Record Stored)) :=
  recover id source ((prefixRows rows).find? (fun r => r.callId == id && r.source == source))

theorem fragment_hides_arbitrary_later_rows (id : Model.ToolCallId) (seq : Nat) (rows : List Stored)
    (tail : List (Record Stored)) :
    recoverRows id seq (rows.map Record.complete ++ .fragment :: tail) =
      recover id seq (rows.find? (fun r => r.callId == id && r.source == seq)) := by
  simp [recoverRows, torn_tail]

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

/-- After a bad terminated line, any number of nonterminal lines leaves the
committed prefix intact. A subsequent turn/end exposes the earlier corruption. -/
theorem later_turn_end_exposes_middle_corruption (n : Nat) (tail : List PhysicalLine)
    (noEnd : .turnEnd ∉ tail) :
    scanLine false (tail.foldl (scanLine false) (scanLine false (.reading n) .malformed)) .turnEnd = .refused n := by
  change scanLine false (tail.foldl (scanLine false) (.damaged n)) .turnEnd = .refused n
  induction tail with
  | nil => rfl
  | cons line rest ih =>
    have remaining : .turnEnd ∉ rest := fun h => noEnd (List.mem_cons_of_mem _ h)
    have ne : line ≠ .turnEnd := fun h => noEnd (by simp [h])
    have held : scanLine false (.damaged n) line = .damaged n := by cases line <;> simp_all [scanLine]
    simpa only [List.foldl_cons, held] using ih remaining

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

/-- LF is the only byte that commits a logical row, including at chunk boundaries. -/
def committedLinesRefinement : Smh.Refinement (Model.historyFeed (α := Nat) [])
    (⟨0,fun count (byte : Nat) => if byte = 10 then count + 1 else count⟩ : Smh.Machine Nat Nat) where
  state bytes := (bytes.foldl byteStep {}).records
  event := some
  init := rfl
  step bytes byte := by simp [Model.historyFeed, List.foldl_append, byteStep]; split <;> rfl

/-- The physical cursor counts *all* bytes read, including those beyond the
    last LF. Empty chunks and fragments do not justify dropping pending bytes. -/
def physicalCursorRefinement : Smh.Refinement
    (⟨{},fun s (chunk : List Nat) => chunk.foldl byteStep s⟩ : Smh.Machine Cursor _) Model.byteCursor where
  state := Cursor.seen
  event chunk := some chunk.length
  init := rfl
  step s chunk := by
    induction chunk generalizing s with
    | nil => simp [Model.byteCursor]
    | cons byte rest ih =>
      simp only [List.foldl_cons,List.length_cons,Model.byteCursor]
      rw [ih]
      by_cases lf : byte = 10 <;> simp [byteStep,Model.byteCursor,lf] <;> omega

def sessionTrace (k : Model.CardOccurrence) : Smh.Refinement Model.observedSession
    Model.byteCursor :=
  Model.observeUnit (physicalCursorRefinement) (Model.onSurface k fun
    | .journalBytes bytes => some (bytes.map UInt8.toNat)
    | _ => none)

def sessionJournalOffset (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol {} (fun bytes => .signal k (.journalBytes bytes)))
    Model.byteCursor where
  state s := (s.surfaces k).bytes
  event := fun bytes => some bytes.length
  init := rfl
  step s e := by
    simp [Model.sessionProtocol,Model.sessionStep,Model.surfaceStep,Model.putAt,Model.byteCursor]

theorem sessionJournalOffsetMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks ((sessionJournalOffset k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

def sessionJournalOffsetExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine Model.byteCursor :=
  Model.journalBytesChannel.project k

theorem committedLinesRefinementInHost :
    Model.HostSubstitution (committedLinesRefinement) :=
  Model.substituteInHost _

theorem physicalCursorRefinementInHost :
    Model.HostSubstitution (physicalCursorRefinement) :=
  Model.substituteInHost _

theorem sessionJournalOffsetInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionJournalOffsetExecution k)) :=
  Model.replayInHost _

def nativeInput (k : Model.CardOccurrence) : Model.SessionOp → Option (List Nat)
  | .signal j (.journalBytes bs) => if k = j then some (bs.map UInt8.toNat) else none
  | _ => none

theorem physicalCursorRefinementNative (k : Model.CardOccurrence) :
    Model.NativeAgreement (physicalCursorRefinement) (sessionJournalOffsetExecution k) (nativeInput k) := by
  apply Model.nativeAgreement
  intro e
  cases e <;> try rfl
  case signal j op =>
    by_cases same : k = j <;> cases op <;>
      simp [nativeInput,physicalCursorRefinement,sessionJournalOffsetExecution,Model.SurfaceChannel.project,
        Model.journalBytesChannel,same]
  case stop j => by_cases same : k = j <;> simp [nativeInput,sessionJournalOffsetExecution,Model.SurfaceChannel.project,
      Model.journalBytesChannel,same]

end Unit39
