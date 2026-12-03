import PromptCheckpoint
import «LogScanProgram.types»

namespace HarnessSecurity.LogScan
open PromptHistory Pure

abbrev Bytes := List UInt8
def lf : UInt8 := lsDelimiter.toNat.toUInt8

structure Framing where
  lines : List Bytes := []
  partialLine : Bytes := []
  deriving DecidableEq

def byte (s : Framing) (b : UInt8) : Framing :=
  if b = lf then ⟨s.lines ++ [s.partialLine],[]⟩ else {s with partialLine := s.partialLine ++ [b]}
def feed (s : Framing) (bs : Bytes) := bs.foldl byte s
def chunks (s : Framing) (cs : List Bytes) := cs.foldl feed s
def wire (lines : List Bytes) := lines.flatMap (· ++ [lf])

theorem split_independent (s : Framing) (cs : List Bytes) :
    chunks s cs = feed s cs.flatten := by
  induction cs generalizing s with
  | nil => rfl
  | cons b cs ih => simp [chunks,feed,List.foldl_append] at ih ⊢; exact ih _

theorem no_partial_emission (s : Framing) (bs : Bytes) (clean : lf ∉ bs) :
    feed s bs = ⟨s.lines,s.partialLine ++ bs⟩ := by
  induction bs generalizing s with
  | nil => cases s; simp [feed]
  | cons b bs ih =>
    simp only [List.mem_cons,not_or] at clean
    change feed (byte s b) bs = _
    rw [ih _ clean.2]
    simp [byte,Ne.symm clean.1]

theorem encoded_lines (prior lines : List Bytes) (clean : ∀ b ∈ lines, lf ∉ b) :
    feed ⟨prior,[]⟩ (wire lines) = ⟨prior ++ lines,[]⟩ := by
  induction lines generalizing prior with
  | nil => simp [feed,wire]
  | cons b bs ih =>
    have appendFeed (s : Framing) (x y : Bytes) : feed s (x ++ y) = feed (feed s x) y :=
      List.foldl_append
    simp only [wire,List.flatMap_cons] at *
    rw [appendFeed,appendFeed,no_partial_emission _ _ (clean b (by simp))]
    simpa [feed,byte,List.append_assoc] using ih (prior ++ [b]) (fun x hx => clean x (by simp [hx]))

theorem physical_prefix (cs records : List Bytes) (tail : Bytes)
    (parts : cs.flatten = wire records ++ tail)
    (clean : ∀ r ∈ records, lf ∉ r) (torn : lf ∉ tail) :
    chunks {} cs = ⟨records,tail⟩ := by
  rw [split_independent,parts]
  rw [show feed {} (wire records ++ tail) = feed (feed ⟨[],[]⟩ (wire records)) tail from List.foldl_append,
      encoded_lines _ _ clean,no_partial_emission _ _ torn]
  simp

/-- Outputs of JSON.parse, V4 admission and the current-generation row decoder,
    in the order inspected by consumeEventLine. Payload is the event projection. -/
inductive Row (α : Type)
  | badJson
  | forbidden
  | badEvent (tag : String)
  | good (tag : String) (value : α)

structure Prefix (α : Type) where
  atByte : Nat
  committed : Nat
  events : List α := []
  issue : Bool := false

def consume (mode : String) (s : Prefix α) (len : Nat) (row : Row α) : Option (Prefix α) :=
  let next := s.atByte + len + 1
  let skipped := some {s with atByte := next, issue := true}
  match row with
  | .badJson => if lsStrict mode then none else skipped
  | .forbidden => none
  | .badEvent tag => if lsStrict mode || lsTurnEnd tag then none else skipped
  | .good tag a =>
    if s.issue then (if lsTurnEnd tag then none else skipped)
    else some ⟨next,next,s.events ++ [a],false⟩

/-- The sequential decoder may depend on the state of previously accepted rows. -/
def scan (mode : String) (classify : Prefix α → Bytes → Row α) (s : Prefix α) :
    List Bytes → Option (Prefix α)
  | [] => some s
  | r :: rs => (consume mode s r.length (classify s r)).bind fun next => scan mode classify next rs

theorem gap_blocks_next (mode : String) (s : Prefix α) (gap : s.issue = true)
    (n : Nat) (row : Row α) (after : Prefix α) (ok : consume mode s n row = some after) :
    after.issue = true ∧ after.events = s.events ∧ after.committed = s.committed := by
  cases row <;> simp [consume,gap] at ok <;> grind

theorem gap_blocks_suffix (mode : String) (classify : Prefix α → Bytes → Row α)
    (s after : Prefix α) (rs : List Bytes) (gap : s.issue = true) (ok : scan mode classify s rs = some after) :
    after.events = s.events ∧ after.committed = s.committed := by
  induction rs generalizing s with
  | nil => simp [scan] at ok; subst after; simp
  | cons b bs ih =>
    cases h : consume mode s b.length (classify s b) with
    | none => simp [scan,h] at ok
    | some t =>
      obtain ⟨g,ev,off⟩ := gap_blocks_next _ _ gap _ _ _ h
      have := ih t g (by simpa [scan,h] using ok)
      simp_all

def start (headerBytes : Nat) : Prefix α := ⟨headerBytes,headerBytes,[],false⟩

/-- A physical record and its expected projection, together with the decoded tag. -/
abbrev Record (α : Type) := Bytes × String × α
def bytesOf (rs : List (Record α)) := rs.map Prod.fst
def valuesOf (rs : List (Record α)) := rs.map (·.2.2)
def boundaries (rs : List (Record α)) := (wire (bytesOf rs)).length

/-- Per-record codec contract, evaluated with the true byte/sequence cursor. -/
def AcceptedRows (decode : Prefix α → Bytes → Row α) (s : Prefix α) : List (Record α) → Prop
  | [] => True
  | (b,tag,x)::rs => decode s b = .good tag x ∧
      AcceptedRows decode ⟨s.atByte+b.length+1,s.atByte+b.length+1,s.events++[x],false⟩ rs

theorem accepted_rows (decode : Prefix α → Bytes → Row α) (mode : String) (s : Prefix α)
    (rs : List (Record α)) (aligned : s.committed = s.atByte) (unbroken : s.issue = false)
    (valid : AcceptedRows decode s rs) :
    scan mode decode s (bytesOf rs) = some ⟨s.atByte+boundaries rs,s.atByte+boundaries rs,
        s.events ++ valuesOf rs,false⟩ := by
  induction rs generalizing s with
  | nil => cases s; simp_all [boundaries,wire,scan,bytesOf,valuesOf]
  | cons record rs ih =>
    obtain ⟨b,tag,x⟩ := record
    obtain ⟨first,rest⟩ := valid
    simp only [bytesOf,List.map_cons,scan] at *
    simp only [first,consume,unbroken,Bool.false_eq_true,ite_false,Option.bind_some]
    rw [ih _ rfl rfl rest]
    simp [boundaries,wire,bytesOf,valuesOf,List.append_assoc,Nat.add_assoc,Nat.add_comm]

structure Restored (α : Type) where
  events : List α
  inherited : Nat
  committed : Nat

/-- Plaintext after a separately accepted header. For closed Zstd frames the
    committed/input check is required before consulting a torn final frame. -/
def readBody (decode : Prefix α → Bytes → Row α) (headerBytes inherited : Nat)
    (closed : Bool) (cs : List Bytes) (finishOK : List α → Bool) : Option (Restored α) := do
  let framed := chunks {} cs
  let p ← scan "recoverable" decode (start headerBytes) framed.lines
  if closed && lsIncomplete (Int.ofNat p.committed) (Int.ofNat (headerBytes+cs.flatten.length)) then none
  else if finishOK p.events then some ⟨p.events,inherited,p.committed⟩ else none

theorem read_body_exact (decode : Prefix α → Bytes → Row α) (headerBytes n : Nat)
    (closed : Bool) (cs : List Bytes) (rs : List (Record α)) (tail : Bytes) (finishOK : List α → Bool)
    (physical : cs.flatten = wire (bytesOf rs) ++ tail) (clean : ∀ b ∈ bytesOf rs, lf ∉ b) (torn : lf ∉ tail)
    (valid : AcceptedRows decode (start headerBytes) rs) (finish : finishOK (valuesOf rs) = true) :
    readBody decode headerBytes n closed cs finishOK =
      if closed && !tail.isEmpty then none else some ⟨valuesOf rs,n,headerBytes+boundaries rs⟩ := by
  unfold readBody
  rw [physical_prefix _ _ _ physical clean torn]
  have trace := accepted_rows decode "recoverable" (start headerBytes) rs rfl rfl valid
  change (scan "recoverable" decode (start headerBytes) (bytesOf rs) >>= _) = _
  rw [trace]
  cases closed <;> cases tail <;> simp [start,finish,physical,lsIncomplete,boundaries]
  all_goals omega

structure Recovery (α : Type) where
  view : Restored α
  truncateTo : Option Nat
  recoveredTail : List α

/-- Each element of complete is a decoded complete frame body after the header
    frame. A torn frame supplies its physical offset and the plaintext actually
    released by the partial decompressor (empty when it releases none). -/
def readFrames (decode : Prefix α → Bytes → Row α) (hb n : Nat) (complete : List Bytes)
    (torn : Option (Nat × Bytes)) (finishOK : List α → Bool) : Option (Recovery α) := do
  let framed := chunks {} complete
  let cut ← scan "recoverable" decode (start hb) framed.lines
  if lsIncomplete cut.committed (Int.ofNat (hb + complete.flatten.length)) then none else
    let allBytes := complete ++ torn.toList.map (fun x => x.2)
    let v ← readBody decode hb n false allBytes finishOK
    return ⟨v,torn.map Prod.fst,if torn.isSome then v.events.drop cut.events.length else []⟩

theorem incomplete_closed_frame (decode : Prefix α → Bytes → Row α) (hb n : Nat)
    (cs : List Bytes) (tail : Option (Nat × Bytes)) (finishOK : List α → Bool) (p : Prefix α)
    (scanned : scan "recoverable" decode (start hb) (chunks {} cs).lines = some p)
    (gap : p.committed ≠ hb + cs.flatten.length) : readFrames decode hb n cs tail finishOK = none := by
  have stop : lsIncomplete (Int.ofNat p.committed) (Int.ofNat (hb + cs.flatten.length)) = true := by
    unfold lsIncomplete
    exact decide_eq_true (fun eq => gap (Int.ofNat.inj eq))
  simp only [readFrames,scanned,bind,Option.bind]
  exact ite_eq_left stop

theorem bytesOf_append (before after : List (Record α)) :
    wire (bytesOf (before ++ after)) = wire (bytesOf before) ++ wire (bytesOf after) := by
  simp [wire,bytesOf,List.flatMap_append]

theorem default_reopen (decode : Prefix α → Bytes → Row α) (hb n : Nat) (cs : List Bytes)
    (tail : Option (Nat × Bytes)) (before after : List (Record α)) (fragment : Bytes) (finishOK : List α → Bool)
    (frameBytes : cs.flatten = wire (bytesOf before))
    (tailBytes : (tail.toList.map Prod.snd).flatten = wire (bytesOf after) ++ fragment)
    (clean : ∀ b ∈ bytesOf (before ++ after), lf ∉ b) (partialOK : lf ∉ fragment)
    (validBefore : AcceptedRows decode (start hb) before)
    (validAll : AcceptedRows decode (start hb) (before ++ after))
    (finish : finishOK (valuesOf (before ++ after)) = true) :
    readFrames decode hb n cs tail finishOK = some
      ⟨⟨valuesOf before ++ valuesOf after,n,hb+boundaries (before++after)⟩,
       tail.map Prod.fst,if tail.isSome then valuesOf after else []⟩ := by
  have cleanBefore : ∀ b ∈ bytesOf before, lf ∉ b := by
    intro b mem; apply clean; simp [bytesOf] at mem ⊢; exact Or.inl mem
  have framed : chunks {} cs = ⟨bytesOf before,[]⟩ :=
    physical_prefix _ _ _ (by simpa using frameBytes) cleanBefore (by simp)
  have whole : (cs ++ tail.toList.map (fun x => x.2)).flatten =
      wire (bytesOf (before ++ after)) ++ fragment := by
    simp only [List.flatten_append,frameBytes,bytesOf_append]
    rw [tailBytes,List.append_assoc]
  have body := read_body_exact decode hb n false _ (before ++ after) fragment finishOK
    whole clean partialOK validAll finish
  unfold readFrames
  rw [framed]
  simp only
  rw [accepted_rows _ _ _ _ rfl rfl validBefore]
  simp [start,lsIncomplete,frameBytes,boundaries,body,valuesOf,List.drop_append,← List.map_drop]

/-- Transfer a request index through a clean acknowledged physical prefix; new
    events salvaged from a later frame may add receipts. -/
theorem reopened_request (before after : List (Record Event)) (n : Nat) (rid : String)
    (hit : (indexed n (valuesOf before)).cache.known rid = true) :
    (refresh n (valuesOf before ++ valuesOf after) {}).cache.known rid = true := by
  rw [cold_exact]
  exact indexed_monotone _ _ _ _ hit

def markerStep (marked : Event → Bool) (old : Option Nat) (e : Event) :=
  if lsMarker e.tag (marked e) then some e.seq else old

def inheritedCut (seeded : Bool) (marked : Event → Bool) (es : List Event) : Option Nat :=
  let lastMark := es.foldl (markerStep marked) none
  if seeded = lastMark.isSome then some (lastMark.getD 0) else none

theorem no_later_mark (marked : Event → Bool) (es : List Event) (old : Option Nat)
    (free : ∀ e ∈ es, lsMarker e.tag (marked e) = false) : es.foldl (markerStep marked) old = old := by
  induction es generalizing old with
  | nil => rfl
  | cons e es ih =>
    simp [List.foldl_cons,ih _ (fun x hx => free x (by simp [hx])),markerStep,free e (by simp)]

theorem final_seed_cut (before after : List Event) (e : Event) (marked : Event → Bool)
    (mark : lsMarker e.tag (marked e) = true)
    (lastMark : ∀ x ∈ after, lsMarker x.tag (marked x) = false) :
    inheritedCut true marked (before ++ e :: after) = some e.seq := by
  simp [inheritedCut,List.foldl_append,markerStep,mark,no_later_mark marked after _ lastMark]

theorem no_seed_cut (es : List Event) (marked : Event → Bool)
    (free : ∀ e ∈ es, lsMarker e.tag (marked e) = false) :
    inheritedCut false marked es = some 0 ∧ inheritedCut true marked es = none := by
  simp [inheritedCut,no_later_mark marked es _ free]

/-- At fromRestore's successful shared-frozen boundary, an ordinary end-seed
    marker can be appended. The controller only indexes splices and user messages. -/
def resumed (es : List Event) (marker : Event) :=
  if lsResume ((es.getLast?.map Event.tag).getD "") then es ++ [marker] else es

theorem resume_index (es : List Event) (n : Nat) (marker : Event) (tag : marker.tag = "session/end-seed") :
    (indexed n (resumed es marker)).cache = (indexed n es).cache := by
  unfold resumed
  split
  · simp [indexed,entries,tag,phSkip,List.flatMap_append]
  · rfl

def recoveredKnown (seeded : Bool) (marked : Event → Bool) (marker : Event) (rid : String)
    (result : Option (Recovery Event)) : Option Bool := do
  let r ← result
  let n ← inheritedCut seeded marked r.view.events
  return (indexed n (resumed r.view.events marker)).cache.known rid

/-- From the routed JSONL checkpoint to the retry query of the reopened,
    detached Session. Later complete rows from the torn frame may add requests. -/
theorem checkpoint_to_session (s : AuditQueue.State Event) (log : List Event) (ops : List (Checkpoint.DiskAction Event))
    (ls : List Checkpoint.Listener) (d h : Checkpoint.Status) (routed : AuditQueue.history s = log)
    (owned : Checkpoint.Listener.jsonl true d h ∈ ls)
    (sync : Checkpoint.flush true (PromptCheckpoint.diskState s ops) ls = .ok)
    (decode : Prefix Event → Bytes → Row Event) (hb n : Nat) (cs : List Bytes) (tail : Option (Nat × Bytes))
    (before after : List (Record Event)) (fragment : Bytes) (finishOK : List Event → Bool)
    (persisted : valuesOf before = (PromptCheckpoint.diskState s ops).ack)
    (frameBytes : cs.flatten = wire (bytesOf before))
    (tailBytes : (tail.toList.map Prod.snd).flatten = wire (bytesOf after) ++ fragment)
    (clean : ∀ b ∈ bytesOf (before ++ after), lf ∉ b) (partialOK : lf ∉ fragment)
    (validBefore : AcceptedRows decode (start hb) before)
    (validAll : AcceptedRows decode (start hb) (before ++ after))
    (finish : finishOK (valuesOf (before ++ after)) = true)
    (seeded : Bool) (marked : Event → Bool) (marker : Event) (tag : marker.tag = "session/end-seed")
    (cut : inheritedCut seeded marked (valuesOf before ++ valuesOf after) = some n)
    (rid : String) (hit : (indexed n (log ++ PromptCheckpoint.laterRows ops)).cache.known rid = true) :
    recoveredKnown seeded marked marker rid (readFrames decode hb n cs tail finishOK) = some true := by
  have disk := PromptCheckpoint.covered_log s log ops routed ls d h owned sync
  have remembered : (indexed n (valuesOf before)).cache.known rid = true := by
    rwa [persisted,disk]
  have reopened := default_reopen decode hb n cs tail before after fragment finishOK
    frameBytes tailBytes clean partialOK validBefore validAll finish
  simp [recoveredKnown,reopened,cut,resume_index _ _ marker tag,indexed_monotone _ _ _ _ remembered]

end HarnessSecurity.LogScan
