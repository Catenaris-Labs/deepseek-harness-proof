import ChildSettlement
import PromptCheckpoint
import «NoticeJournalProgram.types»

namespace HarnessSecurity.NoticeJournal
open ChildSettlement Pure AuditQueue Checkpoint

structure Admission where
  residentParent : Bool
  parentClosing : Bool
  acceptsInput : Bool
  messageReady : Bool
  appendOK : Bool

/-- A closing tree uses inject on the parent directly. The other two arms
    check the parent activation if it owns this exact live parent object. -/
def canAppend (mode : String) (ad : Admission) :=
  ad.messageReady && ad.appendOK &&
    (mode == "inject" || !ad.residentParent || (!ad.parentClosing && ad.acceptsInput))

structure Inbox where
  turn : List String
  next : List String
  phase : String
  aborted : Bool
  seq : Nat

/-- Selected fields at session commit. Owner identifies the session carrying
    the row; valueText is the generated structured block, before any later
    diagnostic. Opaque output and timestamps are outside this view. -/
structure Row where
  owner : String
  seq : Nat
  tag : String
  lane : String
  start : Nat
  messageId : String
  kind : String
  form : String
  sender : String
  reason : String
  valueText : Option String
  deriving DecidableEq, Repr

def place (q : Inbox) (mode id : String) :=
  PromptCheckpoint.insertion q.turn q.next (njLane mode == "next-step") q.phase
    (njWakes mode && q.aborted) q.seq ⟨id,njKind,none⟩

def row (i : Identity) (r : Report α) (render : α → String) (id : String)
    (pos : PromptCheckpoint.Insertion) : Row :=
  ⟨i.parentId,pos.event.seq,pos.event.tag,pos.target,pos.start,id,njKind,njForm,i.childId,r.reason,
    r.value.map (fun v => njValue (render v))⟩

def commit (i : Identity) (accepted : Bool) (destination : String) (live : String → Option Parent)
    (ad : Admission) (q : Inbox) (r : Report α) (render : α → String) (id : String) : Option Row := do
  let mode ← route i accepted destination live
  if canAppend mode ad then
    (place q mode id).map (row i r render id)
  else none

theorem commits_iff (i : Identity) (accepted : Bool) (destination : String) (live : String → Option Parent)
    (ad : Admission) (q : Inbox) (r : Report α) (render : α → String) (id : String) :
    (commit i accepted destination live ad q r render id).isSome = true ↔
      ∃ mode, route i accepted destination live = some mode ∧ canAppend mode ad = true ∧
        (q.turn ++ q.next).Nodup ∧ id ∉ q.turn ++ q.next := by
  cases hm : route i accepted destination live with
  | none => simp [commit,hm]
  | some mode =>
    cases ha : canAppend mode ad <;>
      simp [commit,hm,ha,place,PromptCheckpoint.insertion_iff]

theorem committed_fields (i : Identity) (accepted : Bool) (destination : String) (live : String → Option Parent)
    (ad : Admission) (q : Inbox) (r : Report α) (render : α → String) (id : String) (e : Row)
    (h : commit i accepted destination live ad q r render id = some e) :
    ∃ mode, route i accepted destination live = some mode ∧ canAppend mode ad = true ∧
      e = ⟨i.parentId,q.seq,"agent/inbox/spliced",
        pcTarget (pcAborted (njWakes mode) q.phase q.aborted) (njLane mode),
        if e.lane = "next-turn" then q.turn.length else q.next.length,
        id,"subagent-settled","notice",i.childId,r.reason,r.value.map (fun v => njValue (render v))⟩ := by
  cases hm : route i accepted destination live with
  | none => simp [commit,hm] at h
  | some mode =>
    cases ha : canAppend mode ad with
    | false => simp [commit,hm,ha] at h
    | true =>
      cases hp : place q mode id with
      | none => simp [commit,hm,ha,hp] at h
      | some pos =>
        simp [commit,hm,ha,hp] at h
        subst e
        have facts := PromptCheckpoint.inserted_evidence _ _ _ _ _ _ _ _ hp
        obtain ⟨seq,tag,_,lane,start⟩ := facts
        refine ⟨mode,rfl,ha,?_⟩
        simp only [row,seq,tag,start,njKind,njForm,Row.mk.injEq]
        by_cases inject : mode = "inject" <;> by_cases steer : mode = "steer" <;>
          cases phase : (q.phase == "idle") <;> cases ab : q.aborted <;>
          simp_all [njLane,njWakes,pcTarget,pcAborted]

/-- Per-handle observation of the installed session/event listener. An absent
    handle and a claim awaiting adoption both yield none. A present handle
    enqueues a detached copy with the same fields. -/
def recordAt (writers : String → Option Nat) (handle : Nat) (s : State Row) : Option Row → State Row
  | none => s
  | some e => if writers e.owner = some handle then step s (.publish e) else s

theorem buffer_growth_iff (writers : String → Option Nat) (handle : Nat) (s : State Row) (event : Option Row) :
    (recordAt writers handle s event).buffered.length = s.buffered.length + 1 ↔
      ∃ e, event = some e ∧ writers e.owner = some handle := by
  cases event with
  | none => simp [recordAt]
  | some e => by_cases h : writers e.owner = some handle <;> simp [recordAt,h,step]

theorem foreign_writer_unchanged (writers : String → Option Nat) (handle : Nat) (s : State Row)
    (e : Row) (foreign : writers e.owner ≠ some handle) : recordAt writers handle s (some e) = s := by
  simp [recordAt,foreign]

/-- Index into the concatenation of batches acknowledged AFTER this publication.
    This identifies the new occurrence even if older rows have equal values. -/
theorem synced_position (s : State Row) (e : Row) (ops : List (DiskAction Row)) (ls : List Listener)
    (d h : Status) (owned : Listener.jsonl true d h ∈ ls)
    (ok : flush true ((ops.flatMap lowerDisk).foldl step (step s (.publish e))) ls = .ok) :
    let rs := receipts (step s (.publish e)) ops
    (rs.flatMap Receipt.rows)[(pending s).length]? = some e ∧
      ∃ receipt ∈ rs, e ∈ receipt.rows ∧ receipt.syscall "write" = .ok ∧ receipt.syscall "file-sync" = .ok ∧
        (receipt.materialized = false → receipt.syscall "link" = .ok ∧ receipt.syscall "session-dir-sync" = .ok) := by
  dsimp only
  have good := ((flush_succeeds ..).mp ok).2 _ owned
  obtain ⟨idle,empty⟩ := empty_on_success _ _ _ good
  have eqn := successful_drain _ _ idle empty
  rw [ack_has_receipts,history_step] at eqn
  simp only [step,history,emitted,List.append_assoc,List.append_cancel_left_eq] at eqn
  have atPos : ((receipts (step s (.publish e)) ops).flatMap Receipt.rows)[(pending s).length]? = some e := by
    simp only [step] at *
    rw [eqn]; simp
  obtain ⟨rc,member,rowMem⟩ := List.mem_flatMap.mp (List.mem_of_getElem? atPos)
  exact ⟨atPos,rc,member,rowMem,syncs_before_batch_ack _ _ rc.success⟩

theorem synced_structured_origin (p : Nat → Option Nat) (es : List (StructuredCapture.Event α))
    (stop : String) (output : List Block) (i : Identity) (dispose a b accepted : Bool)
    (destination : String) (live : String → Option Parent) (ad : Admission) (q : Inbox)
    (render : α → String) (id : String) (e : Row)
    (placed : commit i accepted destination live ad q
      (settle (ε := Unit) i (.ok (capturedReport p es stop output)) dispose a b).offered render id = some e)
    (text : String) (field : e.valueText = some text)
    (s : State Row) (ops : List (DiskAction Row)) (ls : List Listener) (d h : Status)
    (owned : Listener.jsonl true d h ∈ ls)
    (ok : flush true ((ops.flatMap lowerDisk).foldl step (step s (.publish e))) ls = .ok) :
    ((receipts (step s (.publish e)) ops).flatMap Receipt.rows)[(pending s).length]? = some e ∧
      e.owner = i.parentId ∧ e.sender = i.childId ∧
      ∃ v, text = njValue (render v) ∧ StructuredCapture.Origin p es.reverse v := by
  refine ⟨(synced_position s e ops ls d h owned ok).1,?_⟩
  obtain ⟨_,_,_,fields⟩ := committed_fields _ _ _ _ _ _ _ _ _ _ placed
  have own := congrArg Row.owner fields
  have sender := congrArg Row.sender fields
  have source := congrArg Row.valueText fields
  rw [field] at source
  refine ⟨own,sender,?_⟩
  obtain ⟨v,hv,ht⟩ := Option.map_eq_some_iff.mp source.symm
  exact ⟨v,ht.symm,notice_value_origin (ε := Unit) p es stop output i dispose a b false v hv⟩

/-- Begin with actual local admission and a covering parent flush. The
    occurrence in the newly acknowledged suffix requires both a route to
    the live direct parent and ownership of the live writer for that session. -/
theorem parent_flush_has_notice (i : Identity) (accepted : Bool) (destination : String)
    (live : String → Option Parent) (ad : Admission) (q : Inbox) (r : Report α)
    (render : α → String) (id : String) (writers : String → Option Nat) (handle : Nat)
    (s : State Row) (ops : List (DiskAction Row)) (ls : List Listener) (d h : Status)
    (admitted : (commit i accepted destination live ad q r render id).isSome = true)
    (owner : writers i.parentId = some handle) (owned : Listener.jsonl true d h ∈ ls)
    (ok : flush true ((ops.flatMap lowerDisk).foldl step
      (recordAt writers handle s (commit i accepted destination live ad q r render id))) ls = .ok) :
    ∃ e mode parent, commit i accepted destination live ad q r render id = some e ∧
      live i.parentId = some parent ∧ parent.active = true ∧ parent.root = i.root ∧
      route i accepted destination live = some mode ∧
      e.owner = i.parentId ∧ e.sender = i.childId ∧ e.messageId = id ∧
      ((receipts (recordAt writers handle s (some e)) ops).flatMap Receipt.rows)[(pending s).length]? = some e := by
  obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp admitted
  obtain ⟨mode,hr,_,fields⟩ := committed_fields _ _ _ _ _ _ _ _ _ _ he
  obtain ⟨_,_,parent,hp,active,root,_⟩ := (route_iff ..).mp hr
  have who := congrArg Row.owner fields
  have routed : writers e.owner = some handle := by rw [who]; exact owner
  rw [he] at ok
  simp only [recordAt,routed,ite_true] at ok
  exact ⟨e,mode,parent,he,hp,active,root,hr,who,congrArg Row.sender fields,congrArg Row.messageId fields,
    by simpa [recordAt,routed] using (synced_position s e ops ls d h owned ok).1⟩

end HarnessSecurity.NoticeJournal
