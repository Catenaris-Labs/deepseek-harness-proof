import Unit39.Proofs

/-! The rules of `spec/recovery/unit39-torn-result.md` as theorems about the model.

`byteStep` is the physical line cursor, `prefixRows` and `recoverRows` the committed
prefix a cold reader keeps, `scanLine` the recoverable reader's line scan, and `recover`
and `mayRun` the cold recovery of a call. The original `2e39e70` and the fork `254a15c`
agree on this unit: its comparison shows no difference and no judge rejection on either.
Q39a (whether an unparsable complete line is a recoverable tail) stays a question of the
README; the model follows the implementation on both versions. -/

open Lean

namespace Unit39.Spec

/-- T1: the committed prefix survives; an unterminated tail commits nothing, however the
bytes are chunked. -/
theorem t1_chunks (chunks : List (List Nat)) (start : Cursor) :
    chunks.foldl (fun s chunk => chunk.foldl byteStep s) start = chunks.flatten.foldl byteStep start :=
  chunk_boundaries_do_not_change_cursor (chunks := chunks) (start := start)

theorem t1_unterminated (tail : List Nat) (start : Cursor) (fragment : 10 ∉ tail) :
    (tail.foldl byteStep start).committed = start.committed ∧
    (tail.foldl byteStep start).records = start.records :=
  unterminated_bytes_cannot_commit (tail := tail) (start := start) (fragment := fragment)

theorem t1_torn_tail (xs : List α) (rest : List (Record α)) :
    prefixRows (xs.map Record.complete ++ .fragment :: rest) = xs :=
  torn_tail (xs := xs) (rest := rest)

theorem t1_complete_result (id : Model.ToolCallId) (seq : Nat) (saved : Stored) :
    recover id seq (some saved) = saved :=
  complete_result_preserved (id := id) (seq := seq) (saved := saved)


/-- T2, T3: after an unparsable line the recoverable reader admits nothing more, and a later
turn end exposes the corruption as a refusal. -/
theorem t3_no_later_rows (id : Model.ToolCallId) (seq : Nat) (rows : List Stored)
    (tail : List (Record Stored)) :
    recoverRows id seq (rows.map Record.complete ++ .fragment :: tail) =
      recover id seq (rows.find? (fun r => r.callId == id && r.source == seq)) :=
  fragment_hides_arbitrary_later_rows (id := id) (seq := seq) (rows := rows) (tail := tail)

theorem t2_refused (n : Nat) (tail : List PhysicalLine)
    (noEnd : .turnEnd ∉ tail) :
    scanLine false (tail.foldl (scanLine false) (scanLine false (.reading n) .malformed)) .turnEnd = .refused n :=
  later_turn_end_exposes_middle_corruption (n := n) (tail := tail) (noEnd := noEnd)


/-- T4: a call without a result settles as unknown, once; an old grant does not authorise
the new proposal, only a fresh one does. -/
theorem t4_unknown (id : Model.ToolCallId) (seq : Nat) :
    recover id seq none = ⟨id,seq,.unknown⟩ :=
  missing_result_is_unknown (id := id) (seq := seq)

theorem t4_idempotent (id : Model.ToolCallId) (seq : Nat) (s : Option Stored) :
    recover id seq (some (recover id seq s)) = recover id seq s :=
  recover_twice (id := id) (seq := seq) (s := s)

theorem t4_old_grant (old fresh : Model.ApprovalId) (h : fresh ≠ old) :
    mayRun fresh [old] = false :=
  old_grant_does_not_authorize (old := old) (fresh := fresh) (h := h)

theorem t4_fresh_grant (fresh : Model.ApprovalId) (gs : List Model.ApprovalId) :
    mayRun fresh (fresh :: gs) = true :=
  fresh_grant_authorizes (fresh := fresh) (gs := gs)


end Unit39.Spec
