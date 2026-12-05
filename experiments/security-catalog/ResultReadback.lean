import ResultJournal
import SdkJournal
import ResultEventFields

namespace HarnessSecurity.ResultReadback
open Lean LogScan Checkpoint AuditQueue ResultJournal

/-- Values observed when Session and the message builder mint each event. -/
structure Layout where
  header : Nat → Header
  time : Nat → Nat
  other : Nat → Json

def callEvent (p : Layout) (i : Nat) (b : SlotReferences.Block) :=
  let h := p.header i
  ResultEventFields.envelope ResultEventFields.startTag i (p.time i)
    (ResultEventFields.callData h.turn h.step b.id b.name b.raw) none

def resultEvent (p : Layout) (j : Nat) (b : SlotReferences.Block) (v : Bound) (refs : List Nat) :=
  ResultEventFields.envelope ResultEventFields.endTag j (p.time j)
    (row {p.header j with id := b.id} v.result) (some refs)

/-- Ghost slot keys and live execution identities are erased before encoding. -/
def event (p : Layout) (i : Nat) : SlotReferences.Row Bound → Json
  | .other => p.other i
  | .call _ b => callEvent p i b
  | .result _ b v refs => resultEvent p i b v (refs.filterMap id)

theorem call_occurrence (p : Layout) (log : List (SlotReferences.Row Bound)) (i : Nat)
    (k : SlotReferences.Key) (b : SlotReferences.Block) (src : log[i]? = some (.call k b)) :
    (log.mapIdx (event p))[i]? = some (callEvent p i b) := by
  simp [List.getElem?_mapIdx,src,event]

/-- Writer history at the point of result publication can span acknowledged,
in-flight and queued rows. Only a covering successful flush of this writer
qualifies. Further events and writes may interleave during the drain. -/
def DurablePair (sid : String) (prior : List Json) (i : Nat) (call result : Json) : Prop :=
  ∀ (q : State Json) (ops : List (DiskAction Json)) (ls : List Listener) (d h : Status),
    history q = prior → Listener.jsonl true d h ∈ ls →
    let added := step q (.publish result)
    flush true ((ops.flatMap lowerDisk).foldl step added) ls = .ok →
    let rs := receipts added ops
    SdkJournal.ReopensAt sid q.ack (rs.map Receipt.rows) i call prior.length result ∧
      ∃ r ∈ rs, result ∈ r.rows ∧ r.syscall "write" = .ok ∧ r.syscall "file-sync" = .ok ∧
        (r.materialized = false → r.syscall "link" = .ok ∧ r.syscall "session-dir-sync" = .ok)

theorem flushed_pair (sid : String) (prior : List Json) (i : Nat) (call result : Json)
    (origin : prior[i]? = some call) : DurablePair sid prior i call result := by
  intro q ops ls d h aligned member added ok rs
  have order := top_level_receipt_contents added ops ls d h member true false
    ((top_level_gate ..).mpr ⟨ok,rfl⟩)
  have rows : q.ack ++ (rs.map Receipt.rows).flatten =
      prior ++ (result :: (ops.flatMap lowerDisk).flatMap emitted) := by
    change q.ack ++ (receipts added ops).flatMap Receipt.rows = _
    rw [order,← aligned]
    simp [added,step,history,pending,List.append_assoc]
  refine ⟨?_,(NoticeJournal.synced_position q result ops ls d h member ok).2⟩
  intro compressed header path canonical resolved line encode unpack disk chunks hb inherited decode finishOK allRows records same opened old codec clean valid finish
  have restored := NoticeRecovery.readback_batches compressed sid header path canonical resolved same line
    Fork.kind encode unpack disk chunks opened q.ack old (rs.map Receipt.rows) hb inherited decode finishOK codec clean valid finish
  rw [restored]
  simp only [Option.bind_some,rows]
  exact ⟨(List.getElem?_append_left (List.getElem?_eq_some_iff.mp origin).choose).trans origin,by simp⟩

/-- The installed top-level checkpoint is traversed before native execution.
The start row is in a batch acknowledged by this writer; older occurrences
with the same public ID cannot stand in for this publication. -/
theorem pre_body_call_receipt (p : Layout) (i : Nat) (b : SlotReferences.Block)
    (q : State Json) (ops : List (DiskAction Json)) (ls : List Listener) (d h : Status)
    (aborted : Bool) (route : Listener.jsonl true d h ∈ ls)
    (passed : toolNext true false aborted
      (flush true ((ops.flatMap lowerDisk).foldl step (step q (.publish (callEvent p i b)))) ls) = true) :
    let rs := receipts (step q (.publish (callEvent p i b))) ops
    aborted = false ∧ (rs.flatMap Receipt.rows)[(pending q).length]? = some (callEvent p i b) ∧
      ∃ receipt ∈ rs, callEvent p i b ∈ receipt.rows ∧
        receipt.syscall "write" = .ok ∧ receipt.syscall "file-sync" = .ok ∧
        (receipt.materialized = false → receipt.syscall "link" = .ok ∧ receipt.syscall "session-dir-sync" = .ok) := by
  obtain ⟨flushed,active⟩ := (top_level_gate ..).mp passed
  exact ⟨active,NoticeJournal.synced_position _ _ _ _ _ _ route flushed⟩

/-- Source slot -> exact event payloads -> acknowledged bytes -> two
positions in the cold file. Distinct occurrences may share their public ID. -/
theorem completed_slot_readback (plan : Nat → List SlotReferences.Block) (before : Nat)
    (actions : List (SlotReferences.Action Bound)) (g exec : Nat) (b : SlotReferences.Block)
    (cell : SlotReferences.Cell Bound) (raw : ToolCompletion.Record) (finish : Bound → ToolCompletion.Record)
    (p : Layout) (sid : String)
    (hb : (plan g)[(SlotReferences.run plan true (SlotReferences.initial before) actions).committed g]? = some b)
    (hc : (SlotReferences.run plan true (SlotReferences.initial before) actions).cells
      (g,(SlotReferences.run plan true (SlotReferences.initial before) actions).committed g) = some cell)
    (ready : cell.ready = some ⟨some exec,raw⟩) :
    let s := SlotReferences.run plan true (SlotReferences.initial before) actions
    let k := (g,s.committed g)
    let v : Bound := ⟨some exec,finish ⟨some exec,raw⟩⟩
    let next := SlotReferences.step plan true s (.commit g (fun x => some {x with result := finish x}))
    ∃ i, s.log[i]? = some (.call k b) ∧
      (next.log.mapIdx (event p)) = s.log.mapIdx (event p) ++ [resultEvent p s.log.length b v [i]] ∧
      DurablePair sid (s.log.mapIdx (event p)) i (callEvent p i b) (resultEvent p s.log.length b v [i]) := by
  dsimp only
  obtain ⟨i,src,written,_,_⟩ := completed_slot_evidence plan before actions g exec b cell raw finish [] (p.header 0) hb hc ready
  refine ⟨i,src,?_,flushed_pair _ _ _ _ _ (call_occurrence _ _ _ _ _ src)⟩
  rw [written,List.mapIdx_append]
  simp [event]

/-- The skipped path issues the call and synthetic result consecutively.
Successful persistence of this pair entails no native body or observer call. -/
theorem synthetic_pair_readback (plan : Nat → List SlotReferences.Block)
    (s : SlotReferences.State Bound) (k : SlotReferences.Key) (b : SlotReferences.Block)
    (hb : (plan k.1)[k.2]? = some b) (p : Layout) (sid : String) :
    let i := s.log.length
    let v : Bound := ⟨none,ToolCompletion.decode ResultJournalFields.skipped⟩
    let prior := s.log ++ [.call k b]
    (SlotReferences.step plan true s (.skip k v true)).log = prior ++ [.result k b v [some i]] ∧
      DurablePair sid (prior.mapIdx (event p)) i (callEvent p i b) (resultEvent p prior.length b v [i]) := by
  refine ⟨SlotReferences.skip_writes_pair _ _ _ _ _ hb,flushed_pair _ _ _ _ _ ?_⟩
  apply call_occurrence _ _ _ k
  simp

end HarnessSecurity.ResultReadback
