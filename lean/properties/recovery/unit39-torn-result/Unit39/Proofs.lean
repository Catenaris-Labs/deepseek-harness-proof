import Unit39.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit39

attribute [local simp] Model.resumedValue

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

theorem torn_tail (xs : List α) (rest : List (Record α)) :
    prefixRows (xs.map Record.complete ++ .fragment :: rest) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa [prefixRows] using ih

theorem missing_result_is_unknown (id : Model.ToolCallId) (seq : Nat) :
    recover id seq none = ⟨id,seq,.unknown⟩ := rfl

theorem complete_result_preserved (id : Model.ToolCallId) (seq : Nat) (saved : Stored) :
    recover id seq (some saved) = saved := rfl

theorem recover_twice (id : Model.ToolCallId) (seq : Nat) (s : Option Stored) :
    recover id seq (some (recover id seq s)) = recover id seq s := rfl

theorem old_grant_does_not_authorize (old fresh : Model.ApprovalId) (h : fresh ≠ old) :
    mayRun fresh [old] = false := by simp [mayRun, h]

theorem fresh_grant_authorizes (fresh : Model.ApprovalId) (gs : List Model.ApprovalId) :
    mayRun fresh (fresh :: gs) = true := by simp [mayRun]

theorem fragment_hides_arbitrary_later_rows (id : Model.ToolCallId) (seq : Nat) (rows : List Stored)
    (tail : List (Record Stored)) :
    recoverRows id seq (rows.map Record.complete ++ .fragment :: tail) =
      recover id seq (rows.find? (fun r => r.callId == id && r.source == seq)) := by
  simp [recoverRows, torn_tail]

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
