import ColdRewrite

namespace HarnessSecurity.ColdReopen
open LogScan ColdRewrite

def appendRecovered (seq : α → Nat) (encode : List α → Bytes) (physical : Bytes) (newRows : List α)
    (plans : List Plan) (r : Option (Recovery α)) : Option (Handle α) :=
  r.bind fun recovered => checkedTries seq encode newRows (opened physical recovered) plans

/-- Compose the torn-frame reader, write-handle initialization and resumed
mutation. stable includes the header and all physically complete frames. -/
theorem torn_frame_append (decode : Prefix α → Bytes → Row α) (hb n : Nat) (blocks : List Bytes)
    (stable torn released : Bytes) (before after : List (Record α)) (fragment : Bytes)
    (finishOK : List α → Bool) (frameBytes : blocks.flatten = wire (bytesOf before))
    (tailBytes : released = wire (bytesOf after) ++ fragment)
    (clean : ∀ b ∈ bytesOf (before ++ after), lf ∉ b) (partialOK : lf ∉ fragment)
    (validBefore : AcceptedRows decode (start hb) before)
    (validAll : AcceptedRows decode (start hb) (before ++ after))
    (finish : finishOK (valuesOf (before ++ after)) = true)
    (seq : α → Nat) (encode : List α → Bytes) (newRow : α) (newRows : List α) (plans : List Plan) (t : Handle α)
    (done : appendRecovered seq encode (stable ++ torn) (newRow::newRows) plans
      (readFrames decode hb n blocks (some (stable.length,released)) finishOK) = some t) :
    t = ⟨stable ++ ColdRewrite.tailBytes encode (some (valuesOf after)) ++ encode (newRow::newRows),
         (before.length + after.length) + (newRow::newRows).length,none,none⟩ ∧
    ∀ i row, (newRow::newRows)[i]? = some row → seq row = before.length + after.length + i := by
  have old := default_reopen decode hb n blocks (some (stable.length,released)) before after fragment finishOK
    frameBytes (by simpa using tailBytes) clean partialOK validBefore validAll finish
  simp only [appendRecovered,old,Option.bind_some] at done
  have result := checked_retry_exact _ _ _ _ _ _ _ done
  have final := result.2
  constructor
  · simpa [complete,retained,opened,valuesOf,Option.elim] using final
  · intro i row found
    simpa [opened,valuesOf] using accepted_seq _ _ _ _ result.1 i row found

/-- On raw JSONL the reader supplies a committed byte count. An unterminated
fragment is truncated; there are no compressed-frame records to replay. -/
theorem raw_append (decode : Prefix α → Bytes → Row α) (header : Bytes) (n : Nat)
    (cs : List Bytes) (rs : List (Record α)) (tail : Bytes) (finishOK : List α → Bool)
    (parts : cs.flatten = wire (bytesOf rs) ++ tail)
    (clean : ∀ b ∈ bytesOf rs, lf ∉ b) (partialOK : lf ∉ tail)
    (valid : AcceptedRows decode (start header.length) rs) (finish : finishOK (valuesOf rs) = true)
    (seq : α → Nat) (encode : List α → Bytes) (x : α) (xs : List α) (plans : List Plan) (t : Handle α)
    (done : appendRecovered seq encode (header ++ cs.flatten) (x::xs) plans
      ((readBody decode header.length n false cs finishOK).map (fun r =>
        ⟨r, if r.committed < header.length + cs.flatten.length then some r.committed else none, []⟩)) = some t) :
    t = ⟨(header ++ wire (bytesOf rs)) ++ encode (x::xs),rs.length + (x::xs).length,none,none⟩ := by
  have old := read_body_exact decode header.length n false cs rs tail finishOK parts clean partialOK valid finish
  simp only [Bool.false_and,Bool.false_eq_true,ite_false] at old
  simp only [appendRecovered,old,Option.map_some,Option.bind_some] at done
  have result := checked_retry_exact _ _ _ _ _ _ _ done
  have final := result.2
  have stable : (header ++ wire (bytesOf rs)).length = header.length + boundaries rs := by
    simp [boundaries]
  cases tail with
  | nil =>
    simpa [complete,retained,opened,tailBytes,valuesOf,Option.elim,parts,boundaries] using final
  | cons byte rest =>
    have less : header.length + boundaries rs < header.length + cs.flatten.length := by
      simp [parts,boundaries]
    simpa [complete,retained,opened,tailBytes,valuesOf,Option.elim,less,parts,
      ← List.append_assoc,← stable] using final

/-- The codec contract is stated per complete output frame. Given that
contract and accepted canonical record encodings, the second cold read sees the
original rows, salvaged rows and the newly appended rows in exactly this order. -/
theorem reread (decode : Prefix α → Bytes → Row α) (hb n : Nat)
    (unframe : Bytes → Option (List Bytes)) (encode : List α → Bytes) (stable disk : Bytes)
    (blocks : List Bytes) (before after freshRows : List (Record α)) (finishOK : List α → Bool)
    (prior : unframe stable = some blocks) (oldBytes : blocks.flatten = wire (bytesOf before))
    (codec : ∀ f cs (rs : List (Record α)), rs ≠ [] → unframe f = some cs →
      unframe (f ++ encode (valuesOf rs)) = some (cs ++ [wire (bytesOf rs)]))
    (physical : disk = stable ++ ColdRewrite.tailBytes encode (some (valuesOf after)) ++ encode (valuesOf freshRows))
    (nonempty : freshRows ≠ [])
    (clean : ∀ b ∈ bytesOf ((before ++ after) ++ freshRows), lf ∉ b)
    (valid : AcceptedRows decode (start hb) ((before ++ after) ++ freshRows))
    (finish : finishOK (valuesOf ((before ++ after) ++ freshRows)) = true) :
    ((unframe disk).bind (fun cs => (readFrames decode hb n cs none finishOK).map
      (fun r => (r.view.events,r.truncateTo,r.recoveredTail)))) =
      some (valuesOf before ++ valuesOf after ++ valuesOf freshRows,none,[]) := by
  have middle : ∃ cs, unframe (stable ++ ColdRewrite.tailBytes encode (some (valuesOf after))) = some cs ∧
      cs.flatten = wire (bytesOf (before ++ after)) := by
    cases after with
    | nil => exact ⟨blocks,by simpa [valuesOf,ColdRewrite.tailBytes] using prior,by simpa using oldBytes⟩
    | cons a as =>
      refine ⟨_,codec stable blocks (a::as) (by simp) prior,?_⟩
      simp [oldBytes,bytesOf_append]
  obtain ⟨cs,decoded,frameBytes⟩ := middle
  have last := codec _ cs freshRows nonempty decoded
  have allBytes : (cs ++ [wire (bytesOf freshRows)]).flatten = wire (bytesOf ((before ++ after) ++ freshRows)) := by
    simp [frameBytes,bytesOf_append]
  have restored := default_reopen decode hb n _ none ((before ++ after) ++ freshRows) [] [] finishOK
    allBytes (by rfl) (by simpa using clean) (by simp) valid (by simpa using valid) (by simpa using finish)
  rw [physical,last]
  simp only [Option.bind_some,restored,Option.map_some]
  simp [valuesOf]

/-- Starting with the output of the torn-frame scanner, reopen for writing,
retry a contiguous batch on the live handle, and cold-read the resulting file
again. A final fault-free attempt suffices. No independent assertion about
the final file's contents or the success of an earlier attempt is required. -/
theorem reopen_repair_read (decode : Prefix α → Bytes → Row α) (hb n : Nat)
    (unframe : Bytes → Option (List Bytes)) (encode : List α → Bytes) (seq : α → Nat)
    (stable torn released fragment : Bytes) (blocks : List Bytes) (before after : List (Record α))
    (first : Record α) (rest : List (Record α)) (finishOK : List α → Bool) (plans : List Plan)
    (prior : unframe stable = some blocks) (oldBytes : blocks.flatten = wire (bytesOf before))
    (releasedBytes : released = wire (bytesOf after) ++ fragment) (partialOK : lf ∉ fragment)
    (clean : ∀ b ∈ bytesOf ((before ++ after) ++ first::rest), lf ∉ b)
    (validBefore : AcceptedRows decode (start hb) before)
    (validOld : AcceptedRows decode (start hb) (before ++ after))
    (finishOld : finishOK (valuesOf (before ++ after)) = true)
    (valid : AcceptedRows decode (start hb) ((before ++ after) ++ first::rest))
    (finish : finishOK (valuesOf ((before ++ after) ++ first::rest)) = true)
    (good : accepts seq (before.length + after.length) 0 (valuesOf (first::rest)) = true)
    (codec : ∀ f cs (rs : List (Record α)), rs ≠ [] → unframe f = some cs →
      unframe (f ++ encode (valuesOf rs)) = some (cs ++ [wire (bytesOf rs)])) :
    ((appendRecovered seq encode (stable ++ torn) (valuesOf (first::rest)) (plans ++ [healthy])
      (readFrames decode hb n blocks (some (stable.length,released)) finishOK)).bind
      (fun t => (unframe t.file).bind (fun cs => (readFrames decode hb n cs none finishOK).map
        (fun r => (r.view.events,r.truncateTo,r.recoveredTail))))) =
      some (valuesOf before ++ valuesOf after ++ valuesOf (first::rest),none,[]) := by
  have cleanOld : ∀ b ∈ bytesOf (before ++ after), lf ∉ b := by
    intro b mem
    apply clean
    simp only [bytesOf,List.map_append,List.mem_append] at mem ⊢
    exact Or.inl mem
  have cold := default_reopen decode hb n blocks (some (stable.length,released)) before after fragment finishOK
    oldBytes (by simpa using releasedBytes) cleanOld partialOK validBefore validOld finishOld
  rw [appendRecovered,cold]
  simp only [Option.bind_some]
  let st : Handle α := ⟨stable++torn,(valuesOf before ++ valuesOf after).length,
    some stable.length,some (valuesOf after)⟩
  have cons : valuesOf (first::rest) = first.2.2 :: valuesOf rest := rfl
  have allowed : accepts seq st.cursor 0 (first.2.2 :: valuesOf rest) = true := by
    simpa [st,valuesOf] using good
  have commit := eventually_commit seq encode st first.2.2 (valuesOf rest) plans allowed
  change ((checkedTries seq encode (valuesOf (first::rest)) st (plans ++ [healthy])).bind _) = _
  rw [cons,commit]
  simp only [Option.bind_some]
  have physical : (complete encode st (first.2.2 :: valuesOf rest)).file =
      stable ++ ColdRewrite.tailBytes encode (some (valuesOf after)) ++ encode (valuesOf (first::rest)) := by
    simp [complete,retained,st,Option.elim,cons]
  simpa only [cons] using reread decode hb n unframe encode stable _ blocks before after (first::rest) finishOK
    prior oldBytes codec physical (by simp) clean valid finish

/-- A second process sees the physical bytes available at open time. If it
opens after an effective truncate but before the recovered batch is rewritten,
only the complete-frame records are available. The first live handle may
still have additional rows in memory. No claim about unsynced OS writes. -/
theorem reopen_between_truncate_and_rewrite (decode : Prefix α → Bytes → Row α) (hb n : Nat)
    (unframe : Bytes → Option (List Bytes)) (stable torn : Bytes) (blocks : List Bytes)
    (before : List (Record α)) (salvaged : List α) (finishOK : List α → Bool)
    (prior : unframe stable = some blocks) (plaintext : blocks.flatten = wire (bytesOf before))
    (clean : ∀ b ∈ bytesOf before, lf ∉ b) (valid : AcceptedRows decode (start hb) before)
    (finish : finishOK (valuesOf before) = true) :
    let s : Handle α := ⟨stable ++ torn,before.length + salvaged.length,some stable.length,some salvaged⟩
    match trim .ok s with
    | .error _ => False
    | .ok t => t.pending = some salvaged ∧
      ((unframe t.file).bind (fun cs => (readFrames decode hb n cs none finishOK).map
        (fun r => (r.view.events,r.truncateTo,r.recoveredTail)))) = some (valuesOf before,none,[]) := by
  have old := default_reopen decode hb n blocks none before [] [] finishOK plaintext
    (by rfl) (by simpa using clean) (by simp) valid (by simpa using valid) (by simpa using finish)
  simp [trim,prior,old,valuesOf]

end HarnessSecurity.ColdReopen
