import NoticeJournal
import LogScan

namespace HarnessSecurity.NoticeRecovery
open Checkpoint AuditQueue LogScan Pure

/-- Cold cache, a successfully decoded current header, and no cancellation.
    Different path strings require two successful realpath results. -/
def identityOK (wanted header path canonical : String) (resolved : Option (String × String)) : Bool :=
  !njWrongId header wanted && (!njOtherPath path canonical ||
    resolved.any (fun (actual,expected) => njSameResolved actual expected))

theorem identity_iff (wanted header path canonical : String) (resolved : Option (String × String)) :
    identityOK wanted header path canonical resolved = true ↔
      header = wanted ∧ (path = canonical ∨ ∃ p, resolved = some (p,p)) := by
  cases resolved with
  | none => simp [identityOK,njWrongId,njOtherPath]
  | some pair => obtain ⟨a,b⟩ := pair; simp [identityOK,njWrongId,njOtherPath,njSameResolved]; grind

/-- The input to this stage is the artifact body after the accepted header.
    unpack returns plaintext chunks for raw JSONL or complete zstd frames. -/
def cold (compressed : Bool) (wanted header path canonical : String) (resolved : Option (String × String))
    (unpack : Bytes → Option (List Bytes)) (disk : Bytes) (hb inherited : Nat)
    (decode : Prefix α → Bytes → LogScan.Row α) (finishOK : List α → Bool) : Option (List α) := do
  let cs ← unpack disk
  let events ← if compressed then
    (readFrames decode hb inherited cs none finishOK).map (·.view.events)
  else (readBody decode hb inherited false cs finishOK).map (·.events)
  if identityOK wanted header path canonical resolved then some events else none

theorem foreign_header_unreadable (compressed : Bool) (wanted header path canonical : String)
    (resolved : Option (String × String)) (unpack : Bytes → Option (List Bytes)) (disk : Bytes)
    (hb inherited : Nat) (decode : Prefix α → Bytes → LogScan.Row α) (finishOK : List α → Bool)
    (wrong : header ≠ wanted) : cold compressed wanted header path canonical resolved unpack disk hb inherited decode finishOK = none := by
  have h : identityOK wanted header path canonical resolved = false := by
    cases h : identityOK wanted header path canonical resolved
    · rfl
    · exact False.elim (wrong ((identity_iff ..).mp h).1)
  simp [cold,h,bind,Option.bind]
  grind

def records (line : α → Bytes) (tag : α → String) (rows : List α) : List (Record α) :=
  rows.map fun x => (line x,tag x,x)

private theorem values_records (line : α → Bytes) (tag : α → String) (rows : List α) :
    valuesOf (records line tag rows) = rows := by simp [valuesOf,records,List.map_map,Function.comp_def]

/-- Append each acknowledged batch's physical encoding in receipt order. -/
def appendBatches (encode : List α → Bytes) (disk : Bytes) (batches : List (List α)) : Bytes :=
  batches.foldl (fun f rows => f ++ encode rows) disk

private theorem batch_plaintext (line : α → Bytes) (encode : List α → Bytes)
    (unpack : Bytes → Option (List Bytes))
    (disk : Bytes) (cs : List Bytes) (prior : unpack disk = some cs) (batches : List (List α))
    (codec : ∀ rows ∈ batches, ∀ f blocks, unpack f = some blocks →
      ∃ next, unpack (f ++ encode rows) = some next ∧ next.flatten = blocks.flatten ++ wire (rows.map line)) :
    ∃ chunks, unpack (appendBatches encode disk batches) = some chunks ∧
      chunks.flatten = cs.flatten ++ wire (batches.flatten.map line) := by
  induction batches generalizing disk cs with
  | nil => exact ⟨cs,prior,by simp [wire]⟩
  | cons rows rest ih =>
    obtain ⟨next,opened,joined⟩ := codec rows (by simp) disk cs prior
    obtain ⟨chunks,ok,flat⟩ := ih _ _ opened (fun xs member => codec xs (by simp [member]))
    exact ⟨chunks,ok,by simpa [joined,wire,List.flatMap_append,List.append_assoc] using flat⟩

/-- Reopen any complete sequence of acknowledged batches, including mixed
    event types. The codec premise is per append; path and header identity
    are checked by the cold reader. -/
theorem readback_batches (compressed : Bool) (wanted header path canonical : String) (resolved : Option (String × String))
    (same : identityOK wanted header path canonical resolved = true)
    (line : α → Bytes) (tag : α → String) (encode : List α → Bytes)
    (unpack : Bytes → Option (List Bytes)) (disk : Bytes) (cs : List Bytes)
    (prior : unpack disk = some cs) (older : List α) (oldBytes : cs.flatten = wire (older.map line))
    (batches : List (List α)) (hb inherited : Nat) (decode : Prefix α → Bytes → LogScan.Row α)
    (finishOK : List α → Bool) :
    let rows := older ++ batches.flatten
    let rs := records line tag rows
    (∀ batch ∈ batches, ∀ f chunks, unpack f = some chunks →
      ∃ next, unpack (f ++ encode batch) = some next ∧ next.flatten = chunks.flatten ++ wire (batch.map line)) →
    (∀ b ∈ bytesOf rs, lf ∉ b) → AcceptedRows decode (start hb) rs → finishOK rows = true →
    cold compressed wanted header path canonical resolved unpack (appendBatches encode disk batches)
      hb inherited decode finishOK = some rows := by
  intro rows rs codec clean valid finish
  obtain ⟨chunks,physical,flat⟩ := batch_plaintext line encode unpack disk cs prior batches codec
  have body : chunks.flatten = wire (bytesOf rs) := by
    simpa [rs,records,bytesOf,List.map_map,Function.comp_def,rows,oldBytes,wire,List.flatMap_append] using flat
  have vs : valuesOf rs = rows := values_records ..
  have finished : finishOK (valuesOf rs) = true := vs ▸ finish
  cases compressed
  · have read := read_body_exact decode hb inherited false chunks rs [] finishOK (by simpa using body)
        clean (by simp) valid finished
    simp [cold,physical,read,same,vs]
  · have read := default_reopen decode hb inherited chunks none rs [] [] finishOK body rfl
        (by simpa using clean) (by simp) valid (by simpa using valid) (by simpa using finished)
    simp [cold,physical,read,same,valuesOf,rs,records,Function.comp_def]

/-- Compose the successful writer flush with the cold reader. The codec
    contract applies to one batch at a time. It does not assume a final file
    layout or the offset of the notice returned by the reader. -/
theorem flushed_notice_readback (i : ChildSettlement.Identity) (accepted : Bool) (destination : String)
    (live : String → Option ChildSettlement.Parent) (ad : NoticeJournal.Admission) (q : NoticeJournal.Inbox)
    (r : ChildSettlement.Report α) (render : α → String) (id : String) (e : NoticeJournal.Row)
    (placed : NoticeJournal.commit i accepted destination live ad q r render id = some e)
    (writers : String → Option Nat) (handle : Nat) (owner : writers i.parentId = some handle)
    (s : State NoticeJournal.Row)
    (ops : List (DiskAction NoticeJournal.Row)) (ls : List Listener) (d h : Status)
    (owned : Listener.jsonl true d h ∈ ls)
    (ok : flush true ((ops.flatMap lowerDisk).foldl step (NoticeJournal.recordAt writers handle s
      (NoticeJournal.commit i accepted destination live ad q r render id))) ls = .ok)
    (compressed : Bool) (headerId path canonical : String) (resolved : Option (String × String))
    (line : NoticeJournal.Row → Bytes) (encode : List NoticeJournal.Row → Bytes)
    (unpack : Bytes → Option (List Bytes)) (disk : Bytes) (cs : List Bytes)
    (prior : unpack disk = some cs) (oldBytes : cs.flatten = wire (s.ack.map line))
    (hb inherited : Nat) (decode : Prefix NoticeJournal.Row → Bytes → LogScan.Row NoticeJournal.Row)
    (finishOK : List NoticeJournal.Row → Bool) :
    let batches := (receipts (step s (.publish e)) ops).map Receipt.rows
    let rows := s.ack ++ batches.flatten
    let rs := records line NoticeJournal.Row.tag rows
    (∀ batch ∈ batches, ∀ f chunks, unpack f = some chunks →
      ∃ next, unpack (f ++ encode batch) = some next ∧ next.flatten = chunks.flatten ++ wire (batch.map line)) →
    (∀ b ∈ bytesOf rs, lf ∉ b) → AcceptedRows decode (start hb) rs → finishOK rows = true →
    e.sender = i.childId ∧ e.messageId = id ∧
    (cold compressed i.parentId headerId path canonical resolved unpack (appendBatches encode disk batches)
      hb inherited decode finishOK).bind (fun es => es[s.ack.length + (pending s).length]?) =
      (if identityOK i.parentId headerId path canonical resolved then some e else none) := by
  intro batches rows rs codec clean valid finish
  obtain ⟨_,_,_,fields⟩ := NoticeJournal.committed_fields _ _ _ _ _ _ _ _ _ _ placed
  have header : e.owner = i.parentId := congrArg NoticeJournal.Row.owner fields
  have adopted : writers e.owner = some handle := by rw [header]; exact owner
  simp only [placed,NoticeJournal.recordAt,adopted,ite_true] at ok
  refine ⟨congrArg NoticeJournal.Row.sender fields,congrArg NoticeJournal.Row.messageId fields,?_⟩
  cases same : identityOK i.parentId headerId path canonical resolved with
  | false =>
    simp [cold,same,bind,Option.bind]
    grind
  | true =>
    have restored := readback_batches compressed i.parentId headerId path canonical resolved same line
      NoticeJournal.Row.tag encode unpack disk cs prior s.ack oldBytes batches hb inherited decode finishOK codec clean valid finish
    rw [restored]
    simpa [rows,batches,List.getElem?_append_right,List.flatMap_def] using (NoticeJournal.synced_position s e ops ls d h owned ok).1

end HarnessSecurity.NoticeRecovery
