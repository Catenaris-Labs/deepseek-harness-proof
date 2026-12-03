import PiReplay
import PiBatchData
import «PiBatchProgram.types»

namespace HarnessSecurity.PiBatch
open PiReplay Pure

/-- Each final outcome is sampled from its own scheduler iteration, after its
after-tool hook. The payload carries an opaque JSON content/details projection. -/
structure Slot where
  call : Call
  details : Option Lean.Json
  failed : Bool

def receipt (s : Slot) := PiBatchData.fields s.call.id s.call.name s.details s.failed

/-- Check the projected wire keys against an independent statement of O1,
including the distinction between absent details and explicit JSON null. -/
theorem wire_fields_exact (id name : String) (details : Option Lean.Json) (failed : Bool) :
    let m := PiBatchData.fields id name details failed
    m.getObjVal? "toolCallId" = .ok (.str id) ∧ m.getObjVal? "toolName" = .ok (.str name) ∧
    m.getObjVal? "isError" = .ok (.bool failed) ∧ (m.getObjVal? "details").toOption = details := by
  cases details <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- Promise.all stores each fulfillment in the array position allocated to
that input promise. Resolve the indicated positions, including immediate jobs. -/
def settle (done : Nat → Bool) : List Nat → Nat → Bool
  | [] => done
  | i :: is => settle (fun j => if j = i then true else done j) is

private theorem settled (done : Nat → Bool) (events : List Nat) (i : Nat) :
    settle done events i = true ↔ i ∈ events ∨ done i = true := by
  induction events generalizing done with
  | nil => simp [settle]
  | cons k ks ih => rw [settle,ih]; by_cases eq : i = k <;> simp [eq, or_comm]

/-- The serial and token-limit loops publish as each slot becomes ready. -/
def ordered (ready : Nat → Bool) (first : Nat) : List Slot → List Lean.Json
  | [] => []
  | s :: ss => if ready first then receipt s :: ordered ready (first+1) ss else []

/-- The parallel loop waits for all entries before its first result-message emit.
The subsequent sink can stop after any prefix of completed message-end events. -/
def published (parallel : Bool) (slots : List Slot) (events : List Nat) (ends : Nat) :=
  let ready := settle (fun _ => false) events
  if parallel && !(List.range slots.length).all ready then []
  else (ordered ready 0 slots).take ends

private theorem ordered_all (slots : List Slot) (first : Nat) (ready : Nat → Bool)
    (allReady : ∀ k < slots.length, ready (first+k) = true) :
    ordered ready first slots = slots.map receipt := by
  induction slots generalizing first with
  | nil => rfl
  | cons s ss ih =>
    have h : ready first = true := by simpa using allReady 0 (by simp)
    simp only [ordered,h,ite_true,List.map_cons,List.cons.injEq,true_and]
    apply ih
    intro k hk
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using allReady (k+1) (by simpa using hk)

private theorem ordered_prefix (slots : List Slot) (ready : Nat → Bool) (first : Nat) :
    (ordered ready first slots) <+: slots.map receipt := by
  induction slots generalizing first with
  | nil => simp [ordered]
  | cons s ss ih =>
    cases h : ready first <;> simp [ordered,h,ih]

theorem parallel_waits (slots : List Slot) (events : List Nat) (ends i : Nat)
    (valid : i < slots.length) (pending : i ∉ events) :
    published true slots events ends = [] := by
  have wait : (List.range slots.length).all (settle (fun _ => false) events) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have := List.all_eq_true.mp h i (List.mem_range.mpr valid)
    simp [settled,pending] at this
  simp [published,wait]

theorem completed_prefix (parallel : Bool) (slots : List Slot) (events : List Nat) (ends : Nat)
    (allDone : ∀ i < slots.length, i ∈ events) :
    published parallel slots events ends = (slots.take ends).map receipt := by
  have ready : ∀ i < slots.length, settle (fun _ => false) events i = true :=
    fun i h => (settled ..).mpr (Or.inl (allDone i h))
  have join := List.all_eq_true.mpr (fun i (h : i ∈ List.range slots.length) => ready i (List.mem_range.mp h))
  simp [published,join,ordered_all slots 0 _ (by simpa using ready),List.map_take]

theorem any_publication_prefix (parallel : Bool) (slots : List Slot) (events : List Nat) (ends : Nat) :
    published parallel slots events ends <+: slots.map receipt := by
  simp only [published]
  split
  · simp
  · exact (List.take_prefix ..).trans (ordered_prefix ..)

theorem published_slot (parallel : Bool) (slots : List Slot) (events : List Nat) (ends i : Nat)
    (visible : i < (published parallel slots events ends).length) :
    (published parallel slots events ends)[i]? = (slots[i]?).map receipt := by
  obtain ⟨rest, eq⟩ := any_publication_prefix parallel slots events ends
  have atIndex := congrArg (fun l : List Lean.Json => l[i]?) eq
  simpa [List.getElem?_append,visible] using atIndex

def fromMessage (stop mode : String) (hasSequential : Bool) (slots : List Slot)
    (events : List Nat) (ends : Nat) :=
  if batchStops stop then []
  else published (!(batchTruncated stop || batchSequential mode hasSequential)) slots events ends

theorem message_complete (stop mode : String) (hasSequential : Bool) (slots : List Slot)
    (events : List Nat) (ends : Nat) (allDone : ∀ i < slots.length, i ∈ events) :
    fromMessage stop mode hasSequential slots events ends =
    if stop = "aborted" ∨ stop = "error" then [] else (slots.take ends).map receipt := by
  simp [fromMessage,batchStops,completed_prefix _ _ _ _ allDone,or_comm]

theorem message_slot (stop mode : String) (hasSequential : Bool) (slots : List Slot)
    (events : List Nat) (ends i : Nat) (h : i < (fromMessage stop mode hasSequential slots events ends).length) :
    (fromMessage stop mode hasSequential slots events ends)[i]? = (slots[i]?).map receipt := by
  cases stopCase : batchStops stop with
  | false =>
    simp only [fromMessage,stopCase,Bool.false_eq_true,ite_false] at h ⊢
    exact published_slot _ slots events ends i h
  | true => simp [fromMessage,stopCase] at h

/-- Finalization events are tagged by their input promise's array position.
This position is available in the scheduler even for identical public IDs and
names. It is a proof label; the result message does not serialize it. -/
structure Finish where
  index : Nat
  details : Option Lean.Json
  failed : Bool

def outcome (events : List Finish) (i : Nat) := events.find? (fun e => e.index == i)

private def attach (events : List Finish) (i : Nat) : List Call → List Slot
  | [] => []
  | c :: cs =>
    let item := match outcome events i with
      | some e => ⟨c,e.details,e.failed⟩
      | none => ⟨c,none,false⟩
    item :: attach events (i+1) cs

private theorem attach_length (events : List Finish) (calls : List Call) (first : Nat) :
    (attach events first calls).length = calls.length := by
  induction calls generalizing first with
  | nil => rfl
  | cons c cs ih => simp [attach,ih]

def fromCompletions (stop mode : String) (hasSequential : Bool) (calls : List Call)
    (events : List Finish) (ends : Nat) :=
  fromMessage stop mode hasSequential (attach events 0 calls) (events.map Finish.index) ends

private theorem attached_receipt (events : List Finish) (calls : List Call) (first i : Nat)
    (c : Call) (e : Finish) (hc : calls[i]? = some c) (he : outcome events (first+i) = some e) :
    (attach events first calls)[i]? = some ⟨c,e.details,e.failed⟩ := by
  induction calls generalizing first i with
  | nil => simp at hc
  | cons h t ih =>
    cases i with
    | zero => simp_all [attach]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hc
      simp only [attach,List.getElem?_cons_succ]
      exact ih (first+1) i hc (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using he)

private theorem ready_at (slots : List Slot) (ready : Nat → Bool) (first i : Nat)
    (h : i < (ordered ready first slots).length) : ready (first+i) = true := by
  induction slots generalizing first i with
  | nil => simp [ordered] at h
  | cons s ss ih =>
    cases r : ready first with
    | false => simp [ordered,r] at h
    | true =>
      cases i with
      | zero => simpa using r
      | succ k =>
        have tail : k < (ordered ready (first+1) ss).length := by simpa [ordered,r] using h
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (first+1) k tail

private theorem was_finalized (parallel : Bool) (slots : List Slot) (events : List Nat) (ends i : Nat)
    (h : i < (published parallel slots events ends).length) : i ∈ events := by
  simp only [published] at h
  split at h
  · simp at h
  · have vis : i < (ordered (settle (fun _ => false) events) 0 slots).length :=
      Nat.lt_of_lt_of_le h (List.take_prefix ..).length_le
    simpa [settled] using ready_at slots _ 0 i vis

/-- Every visible message has both a source call occurrence and an actual
finalization for that position. The first delivered fulfillment supplies the
audited data. A pending slot's placeholder can never be observed. -/
theorem occurrence_receipt (stop mode : String) (hasSequential : Bool) (calls : List Call)
    (events : List Finish) (ends i : Nat)
    (visible : i < (fromCompletions stop mode hasSequential calls events ends).length) :
    ∃ c e, calls[i]? = some c ∧ outcome events i = some e ∧ e.index = i ∧
      (fromCompletions stop mode hasSequential calls events ends)[i]? =
      some (PiBatchData.fields c.id c.name e.details e.failed) := by
  unfold fromCompletions fromMessage at *
  split at visible
  · simp at visible
  rename_i pass
  simp only [pass,Bool.false_eq_true,ite_false]
  have mem := was_finalized _ _ _ _ _ visible
  obtain ⟨w, hw, idx⟩ := List.mem_map.mp mem
  cases found : outcome events i with
  | none =>
    have miss := List.find?_eq_none.mp found w hw
    simp [idx] at miss
  | some e =>
    have size := (any_publication_prefix (!(batchTruncated stop || batchSequential mode hasSequential))
      (attach events 0 calls) (events.map Finish.index) ends).length_le
    have ok : i < calls.length := by simpa [attach_length] using Nat.lt_of_lt_of_le visible size
    refine ⟨calls[i],e,List.getElem?_eq_getElem ok,rfl,?_,?_⟩
    · simpa using List.find?_some found
    · rw [published_slot _ _ _ _ _ visible,attached_receipt events calls 0 i calls[i] e
            (List.getElem?_eq_getElem ok) (by simpa using found)]
      rfl

theorem published_evidence (stop mode : String) (hasSequential : Bool) (calls : List Call)
    (events : List Finish) (ends i : Nat)
    (visible : i < (fromCompletions stop mode hasSequential calls events ends).length) :
    ∃ c e m, calls[i]? = some c ∧ outcome events i = some e ∧ e.index = i ∧
      (fromCompletions stop mode hasSequential calls events ends)[i]? = some m ∧
      m.getObjVal? "toolCallId" = .ok (.str c.id) ∧ m.getObjVal? "toolName" = .ok (.str c.name) ∧
      m.getObjVal? "isError" = .ok (.bool e.failed) ∧ (m.getObjVal? "details").toOption = e.details := by
  obtain ⟨c,e,source,done,index,msg⟩ := occurrence_receipt stop mode hasSequential calls events ends i visible
  exact ⟨c,e,_,source,done,index,msg,wire_fields_exact ..⟩

/-- A crash snapshot that retained exactly the first k result messages in this
batch, before the next user/assistant boundary. Ordinals identify source rows. -/
def originals (first : Nat) : List Slot → List Msg
  | [] => []
  | s :: ss => .result first s.call.id s.call.name :: originals (first+1) ss

private theorem read_ids (ss : List Slot) (n : Nat) :
    resultIds (originals n ss) = ss.map (fun s => s.call.id) := by
  induction ss generalizing n <;> simp [originals,resultIds, *]

private theorem no_synthetic_from_results (ss : List Slot) (n : Nat) : expected (originals n ss) = [] := by
  induction ss generalizing n <;> simp [originals,expected, *]

theorem replay_of_prefix (model : Model) (stop : String) (slots : List Slot) (k : Nat) :
    synth (replay model none (.assistant 0 model stop (slots.map Slot.call) ::
      originals 1 (slots.take k))) =
    if replayDrop stop then [] else ((slots.drop k).filter (fun s => !((slots.take k).map (fun x => x.call.id)).contains s.call.id)).map Slot.call := by
  rw [synthetic_results_exact,no_adapter_ids_unchanged]
  simp only [expected,read_ids,no_synthetic_from_results,List.append_nil]
  cases replayDrop stop <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  generalize h : slots.take k = pre
  generalize ht : slots.drop k = post
  have decomp : slots = pre ++ post := by rw [← h,← ht,List.take_append_drop]
  rw [decomp,List.map_append]
  simp only [missing,List.filter_append]
  have empty : (pre.map Slot.call).filter (fun c => !((pre.map (fun s => s.call.id)).contains c.id)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc
    obtain ⟨s,m,rfl⟩ := List.mem_map.mp hc
    simp [List.mem_map.mpr ⟨s,m,rfl⟩]
  have same (id : String) : piReportMissing id (pre.map (fun s => s.call.id)).toArray = !((pre.map (fun s => s.call.id)).contains id) := by
    simp [piReportMissing]
    grind
  simp_rw [same]
  rw [empty,List.nil_append,List.filter_map]
  rfl

end HarnessSecurity.PiBatch
