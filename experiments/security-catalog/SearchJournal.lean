import SearchCredentialResult
import PiJSONWire
import SearchJournalData
import «SearchJournalProgram.types»

namespace HarnessSecurity.SearchJournal
open Lean SearchCredentialResult SearchJournalData

private def hex (n : Nat) := Char.ofNat (if n < 10 then 48+n else 87+n)

/-- Input elements are JavaScript string-iterator values. An isolated UTF-16
    surrogate is one element. A valid pair is one supplementary code point. -/
def escape (n : Nat) : String :=
  if 0xd800 ≤ n && n ≤ 0xdfff then
    String.ofList ['\\','u',hex (n/4096),hex (n/256%16),hex (n/16%16),hex (n%16)]
  else PiJSONWire.escapeChar (Char.ofNat n)

def quote (s : List Nat) := "\"" ++ String.join (s.map escape) ++ "\""

def wireOps : Ops String := ⟨quote,toString,fun xs => "[" ++ String.intercalate "," xs ++ "]",PiJSONWire.objectText⟩
def jsonOps : Ops Json := ⟨fun s => toJson (KeyAuthorization.render s),toJson,fun xs => .arr xs.toArray,Json.mkObj⟩

structure Fields where
  endpoint : List Nat
  version : List Nat
  model : List Nat
  query : List Nat
  tokens : Nat
  uses : Nat

def dataField (ops : Ops α) (f : Fields) := record ops f.endpoint f.version (payload ops f.model f.query f.tokens f.uses)

def fields (o : WebEgress.MessageOptions) (q : String) : Fields :=
  ⟨units (Pure.searchEndpoint o.base),units o.version,units o.model,units q,o.tokens,o.uses⟩

private theorem decoded (s : String) : KeyAuthorization.render (units s) = s := by
  simp [units,KeyAuthorization.render,List.map_map,Function.comp_def]

private theorem units_append (a b : String) : units a ++ units b = units (a ++ b) := by
  simp [units]

/-- The ordered encoder and the earlier semantic projection describe the same
    successful recordRequest argument for Unicode scalar source strings. -/
theorem record_value (o : WebEgress.MessageOptions) (q : String) :
    dataField jsonOps (fields o q) =
      WebRequestData.record (Pure.searchEndpoint o.base) o.version (WebEgress.payload o q) := by
  simp only [dataField,fields,payload,record,jsonOps,WebEgress.payload,WebRequestData.body,WebRequestData.record,
    units_append,decoded,String.append_empty]
  rfl

def eventLine (f : Fields) (seq time : Nat) :=
  event wireOps (units WebRequestData.recordTag) seq time (dataField wireOps f)

/-- A public recording opportunity. The clock is sampled when the
    Session creates each event; the sequence is allocated by lines below. -/
structure Sample where
  index : Nat
  ctx : Context
  query : String
  time : Nat

def journal (x : Sample) (s : Secrets) :=
  if x.ctx.lookupAbort then none else
    (WebEgress.messageOut x.ctx.options x.query (lookup x.ctx s).outcome x.ctx.timing.early
        x.ctx.timing.recording true x.ctx.timing.late).journal

theorem journal_exact (x : Sample) (s : Secrets) (cap : Nat) (quoteURL host : String → String)
    (wire : WebEgress.Http → SearchResult.Wire) :
    journal x s = (job x.ctx s x.query cap quoteURL host wire).journal := by
  cases stop : x.ctx.lookupAbort <;> cases outcome : (lookup x.ctx s).outcome <;>
    simp [journal,job,Pure.lookupInterrupted,stop,outcome,SearchBatch.child,SearchResult.call,WebEgress.messageOut]
  all_goals rfl

theorem journal_value (x : Sample) (s : Secrets) (v : Json) (hit : journal x s = some v) :
    v = dataField jsonOps (fields x.ctx.options x.query) := by
  rw [record_value]
  cases stop : x.ctx.lookupAbort <;> cases result : (lookup x.ctx s).outcome <;>
    simp [journal,stop,result,WebEgress.messageOut] at hit
  split at hit <;> simp_all

def recorded (x : Sample) (s : Secrets) (seq : Nat) :=
  (journal x s).map fun _ => eventLine (fields x.ctx.options x.query) seq x.time

theorem recorded_private (x : Sample) (s t : Secrets) (seq : Nat)
    (same : lookupStatus x.ctx s = lookupStatus x.ctx t) : recorded x s seq = recorded x t seq := by
  have eq := KeyAuthorization.search_noninterference x.ctx.parse x.ctx.account x.ctx.options x.ctx.base
    s.sources t.sources s.error t.error x.query x.ctx.timing.early x.ctx.timing.recording true x.ctx.timing.late same
  have logs := congrArg Prod.fst eq
  cases stop : x.ctx.lookupAbort
  · exact congrArg (Option.map (fun _ => eventLine (fields x.ctx.options x.query) seq x.time))
      (by simpa only [journal,stop,Bool.false_eq_true,ite_false,KeyAuthorization.searchView,WebEgress.messages,lookup] using logs :
        journal x s = journal x t)
  · simp [recorded,journal,stop]

inductive Slot | other (line : String) | search (x : Sample)
def row (source : Nat → Secrets) (seq : Nat) : Slot → Option String
  | .other line => some line
  | .search x => recorded x (source x.index) seq

/-- The live Session assigns log.length only on commit. A suppressed search
    consumes no sequence number. Other committed rows keep their public bytes. -/
def lines (source : Nat → Secrets) (next : Nat) : List Slot → List String
  | [] => []
  | slot :: rest => match row source next slot with
    | none => lines source next rest
    | some line => line :: lines source (next+1) rest

/-- Native Zstandard is supplied as a function of its exact UTF-8 input.
    header is JSON.stringify(toHeaderLine(...)) before the final LF. -/
inductive Stage | materialize (header : String) | append

def bodyText (rows : List String) := String.intercalate "\n" rows ++ "\n"

def bytes (compress : ByteArray → ByteArray) (mode : String) (stage : Stage) (rows : List String) : ByteArray :=
  let encode := fun (s : String) => if Pure.journalCompressed mode then compress s.toUTF8 else s.toUTF8
  match stage with
  | .append => encode (bodyText rows)
  | .materialize h =>
    let header := encode (h ++ "\n")
    if Pure.journalHeaderOnly rows.length then header else header ++ encode (bodyText rows)

theorem default_first_batch (compress : ByteArray → ByteArray) (h first : String) (rest : List String) :
    bytes compress defaultMode (.materialize h) (first::rest) =
      compress (h ++ "\n").toUTF8 ++ compress (bodyText (first::rest)).toUTF8 := by
  simp [bytes,defaultMode,Pure.journalCompressed,Pure.journalHeaderOnly]
  omega

theorem empty_materialization (compress : ByteArray → ByteArray) (h : String) :
    bytes compress defaultMode (.materialize h) [] = compress (h ++ "\n").toUTF8 := by rfl

theorem batch_private (s t : Nat → Secrets) (next : Nat) (slots : List Slot)
    (same : ∀ x, Slot.search x ∈ slots → lookupStatus x.ctx (s x.index) = lookupStatus x.ctx (t x.index)) :
    lines s next slots = lines t next slots := by
  induction slots generalizing next with
  | nil => rfl
  | cons slot rest ih =>
    have tail := fun n => ih n (fun x mem => same x (by simp [mem]))
    have head : row s next slot = row t next slot := by
      cases slot with
      | other => rfl
      | search x => exact recorded_private _ _ _ next (same x (by simp))
    simp only [lines,head]
    cases row t next slot <;> simp [tail]

theorem write_private (s t : Nat → Secrets) (next : Nat) (slots : List Slot) (stage : Stage) (mode : String)
    (compress : ByteArray → ByteArray)
    (same : ∀ x, Slot.search x ∈ slots → lookupStatus x.ctx (s x.index) = lookupStatus x.ctx (t x.index)) :
    bytes compress mode stage (lines s next slots) = bytes compress mode stage (lines t next slots) :=
  congrArg _ (batch_private s t next slots same)

theorem raw_write_private (s t : Nat → Secrets) (next : Nat) (slots : List Slot) (stage : Stage) (mode : String)
    (compress : ByteArray → ByteArray)
    (valid : ∀ x, Slot.search x ∈ slots → ∀ side ∈ [s x.index,t x.index],
      let ref := x.ctx.options.reference
      side.error ref = none ∧ ∃ src raw key, KeyAuthorization.selected side.sources ref = some (src,raw) ∧
        KeyAuthorization.normalize raw = .ok key) :
    bytes compress mode stage (lines s next slots) = bytes compress mode stage (lines t next slots) := by
  apply write_private
  intro x mem
  have good := valid x mem
  exact ((KeyAuthorization.usable_iff ..).2 (good (s x.index) (by simp))).trans
    ((KeyAuthorization.usable_iff ..).2 (good (t x.index) (by simp))).symm

/-- Successful persistBatch calls. The session header is fixed. A newly
    materialized artifact starts with its header; later writes append. -/
structure Image where
  next : Nat := 0
  materialized : Bool := false
  contents : ByteArray := ByteArray.empty
  deriving BEq

def persist (compress : ByteArray → ByteArray) (mode header : String) (source : Nat → Secrets)
    (image : Image) (slots : List Slot) : Image :=
  let rows := lines source image.next slots
  let content := if image.materialized then image.contents ++ bytes compress mode .append rows
    else bytes compress mode (.materialize header) rows
  ⟨image.next + rows.length,true,content⟩

theorem file_history_private (compress : ByteArray → ByteArray) (mode header : String)
    (s t : Nat → Secrets) (image : Image) (writes : List (List Slot))
    (same : ∀ slots ∈ writes, ∀ x, Slot.search x ∈ slots →
      lookupStatus x.ctx (s x.index) = lookupStatus x.ctx (t x.index)) :
    writes.foldl (persist compress mode header s) image = writes.foldl (persist compress mode header t) image := by
  induction writes generalizing image with
  | nil => rfl
  | cons slots rest ih =>
    have rows := batch_private s t image.next slots (same slots (by simp))
    have step : persist compress mode header s image slots = persist compress mode header t image slots := by
      simp only [persist,rows]
    simp only [List.foldl_cons,step]
    apply ih
    exact fun ws h => same ws (by simp [h])

end HarnessSecurity.SearchJournal
