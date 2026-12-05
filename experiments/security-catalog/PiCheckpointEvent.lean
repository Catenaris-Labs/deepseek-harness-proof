import PiSessionWrite
import PiCheckpointEventData
import «PiCheckpointEventProgram.types»

namespace HarnessSecurity.PiCheckpointEvent
open Lean Fork PiSessionWrite PiCheckpointEventData

def visible (rows : List Json) := rows.filter (fun e => Pure.peVisible (kind e))

def sameSummary (text : String) (e : Json) : Bool :=
  ((val e "summary").getStr?.toOption).any (fun s => Pure.peMatch (kind e) s text)

def selected (rows : List Json) (text : String) := (visible rows).find? (sameSummary text)

inductive Route | manual | threshold (retry : Bool) | overflow (retry : Bool) deriving DecidableEq

structure Summary where
  text : String
  kept : String
  tokensBefore : Nat
  details : Option Json
  usage : Option Json

def notice : Route → Json → Bool → Json
  | .manual => manualNotice
  | .threshold retry => autoNotice "threshold" retry
  | .overflow retry => autoNotice "overflow" retry

def endEvent (route : Route) (x : Summary) (after : Nat) : Json :=
  let manual := manualResult x.text x.kept x.tokensBefore after x.details x.usage
  let auto := autoResult x.text x.kept x.tokensBefore after x.details x.usage
  match route with
  | .manual => manualEnd manual
  | .threshold retry => autoEnd "threshold" retry auto
  | .overflow retry => autoEnd "overflow" retry auto

/-- Successful post-append path. `rows` is the snapshot taken by getEntries
    before refresh and token estimation. The observable boundary is emission. -/
def reports (route : Route) (runner hook : Bool) (rows : List Json) (x : Summary) (after : Nat) :=
  let event := if runner then (selected rows x.text).map (fun row => notice route row hook) else none
  event.toList ++ [endEvent route x after]

/-- Token estimation reads the session again after the refresh callback.
    Its leaf can differ from the snapshot used for the extension event. -/
def estimate (millis : String → Json) (jsonUnits : Json → Nat) (fuel : Nat) (s : Session) : Option Nat := do
  let leaf := s.leaf.elim PiContextProjection.Leaf.empty PiContextProjection.Leaf.named
  let p ← PiContextProjection.restore millis s.index (PiDiskRecovery.activeRows s.rows).getLast? fuel leaf
  return ((p.entries.flatMap Prod.snd).map (PiContextSecrecy.tokens jsonUnits)).sum

def publish (millis : String → Json) (units : Json → Nat) (fuel : Nat) (before : Session)
    (refresh : Session → Session) (route : Route) (hook : Bool)
    (id stamp : String) (x : Summary) : Option (List Json) := do
  let e ← fromLeaf millis fuel before id stamp x.text (some x.kept) x.tokensBefore x.details x.usage (some (toJson hook))
  let saved := memory before e (plan true true before e)
  let after ← estimate millis units fuel (refresh saved)
  return reports route true hook saved.rows x after

theorem selected_first (rows : List Json) (x : String) (row : Json) :
    selected rows x = some row ↔ ∃ before after, visible rows = before ++ row :: after ∧
      (∀ e ∈ before, sameSummary x e = false) ∧ sameSummary x row = true := by
  change (visible rows).find? (sameSummary x) = some row ↔ _
  rw [List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨hit,a,b,eq,miss⟩
    exact ⟨a,b,eq,by simpa using miss,hit⟩
  · rintro ⟨a,b,eq,miss,hit⟩
    exact ⟨hit,a,b,eq,by simpa using miss⟩

theorem selected_after_append (rows : List Json) (e : Json) (x : String)
    (entry : Pure.peVisible (kind e) = true) (same : sameSummary x e = true) :
    selected (rows ++ [e]) x = (selected rows x).orElse (fun _ => some e) := by
  simp [selected,visible,List.find?_append,entry,same]

/-- With a fresh entry, the notification identifies this exact occurrence iff
    no previous visible checkpoint matched its text. -/
theorem reports_new_iff (rows : List Json) (e : Json) (x : String)
    (fresh : e ∉ rows) (entry : Pure.peVisible (kind e) = true) (same : sameSummary x e = true) :
    selected (rows ++ [e]) x = some e ↔ ∀ y ∈ visible rows, sameSummary x y = false := by
  rw [selected_after_append _ _ _ entry same]
  cases prior : selected rows x with
  | none =>
    have miss : (visible rows).find? (sameSummary x) = none := prior
    simpa [List.find?_eq_none] using miss
  | some old =>
    obtain ⟨a,b,layout,_,hit⟩ := (selected_first _ _ _).mp prior
    have inside : old ∈ visible rows := by simp [layout]
    have old_mem : old ∈ rows := (List.mem_filter.mp inside).1
    have different : old ≠ e := by rintro rfl; exact fresh old_mem
    simp [different]
    exact ⟨old,inside,hit⟩

/-- Compose with successful in-memory publication. The end event uses this
    call's result even when an earlier checkpoint supplied the notice. -/
theorem post_append_reports (s : Session) (e : Json) (route : Route) (x : Summary)
    (after : Nat) (hook : Bool) (w : Write) (entry : Pure.peVisible (kind e) = true)
    (same : sameSummary x.text e = true) :
    reports route true hook (settle s e w true).1.rows x after =
      [notice route ((selected s.rows x.text).getD e) hook, endEvent route x after] := by
  rw [(successful_index s e w).1]
  simp only [reports,ite_true,selected_after_append _ _ _ entry same]
  cases selected s.rows x.text <;> rfl

private theorem getField (fs : List (String × Json)) (k : String) (v : Json)
    (keys : (fs.map Prod.fst).Nodup) (member : (k,v) ∈ fs) :
    val (Json.mkObj fs) k = v := by
  let m := Std.TreeMap.Raw.ofList fs compare
  have found : m[k]? = some v := by
    apply Std.TreeMap.Raw.getElem?_ofList_of_mem (k := k) (by simp) _ member
    simpa [List.Nodup,List.pairwise_map] using keys
  change (match m.get? k with | some x => Except.ok x | none => Except.error _).toOption.getD .null = v
  change m.get? k = some v at found
  rw [found]
  rfl

private theorem match_fields (fs : List (String × Json)) (text : String)
    (keys : (fs.map Prod.fst).Nodup) (tag : ("type",toJson "compaction") ∈ fs)
    (summary : ("summary",toJson text) ∈ fs) :
    Pure.peVisible (kind (Json.mkObj fs)) = true ∧ sameSummary text (Json.mkObj fs) = true := by
  simp only [sameSummary,kind,txt,getField _ _ _ keys tag,getField _ _ _ keys summary]
  change true = true ∧ decide ("compaction" = "compaction" ∧ text = text) = true
  simp

private theorem checkpoint_matches (id stamp text : String) (parent kept : Option String) (tokens : Nat)
    (details usage hook system : Option Json) (millis : Json) :
    let row := PiCheckpointRow.make id parent stamp text kept tokens details usage hook system millis
    Pure.peVisible (kind row) = true ∧ sameSummary text row = true := by
  apply match_fields
  · cases details <;> cases usage <;> cases hook <;> cases system <;>
      simp only [Option.toList,List.map_nil,List.map_cons,List.nil_append,
        List.append_nil,List.cons_append] <;> decide
  · simp
  · simp

/-- Once projection has produced a checkpoint, the caller's actual lookup
    guard accepts its type and text, including an empty summary. -/
theorem projected_matches (millis : String → Json) (fuel : Nat) (s : Session) (id stamp : String)
    (x : Summary) (hook : Bool) (row : Json)
    (built : fromLeaf millis fuel s id stamp x.text (some x.kept) x.tokensBefore x.details x.usage
      (some (toJson hook)) = some row) :
    Pure.peVisible (kind row) = true ∧ sameSummary x.text row = true := by
  unfold fromLeaf at built
  cases hp : PiContextProjection.restore millis s.index (PiDiskRecovery.activeRows s.rows).getLast? fuel
      (s.leaf.elim PiContextProjection.Leaf.empty PiContextProjection.Leaf.named) with
  | none => simp [hp] at built
  | some projection =>
    simp [hp] at built
    subst row
    apply checkpoint_matches

theorem published_events (millis : String → Json) (units : Json → Nat) (fuel : Nat) (s : Session)
    (refresh : Session → Session) (route : Route) (hook : Bool) (id stamp : String) (x : Summary)
    (row : Json) (after : Nat)
    (built : fromLeaf millis fuel s id stamp x.text (some x.kept) x.tokensBefore x.details x.usage
      (some (toJson hook)) = some row)
    (counted : estimate millis units fuel (refresh (memory s row (plan true true s row))) = some after) :
    publish millis units fuel s refresh route hook id stamp x =
      some [notice route ((selected s.rows x.text).getD row) hook,endEvent route x after] := by
  obtain ⟨entry,hit⟩ := projected_matches _ _ _ _ _ _ _ _ built
  simp [publish,built,counted]
  have events := post_append_reports s row route x after hook (plan true true s row) entry hit
  simpa [settle] using events

theorem last_report_current (route : Route) (runner hook : Bool) (rows : List Json)
    (x : Summary) (after : Nat) :
    (reports route runner hook rows x after).getLast? = some (endEvent route x after) := by
  simp [reports]

end HarnessSecurity.PiCheckpointEvent
