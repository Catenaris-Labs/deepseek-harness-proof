import DshSdkEvents
import BatchAdmission
import «DshDispatchProgram.types»

namespace HarnessSecurity.DshSdkDispatch
open PiBody DshThinkingPrefix DshBlockAssembly DshReplayWriter DshSdkEvents

def toolBlocks (body : List Value) :=
  body.filter fun b => Pure.dsdTool (stringVal (b.get "type"))

def inputBlock (b : Value) : BatchAdmission.Block :=
  ⟨stringVal (b.get "id"), stringVal (b.get "name"), stringVal (b.get "arguments")⟩

def entryCall (b : Value) : ExecutorEntry.Call := ⟨(inputBlock b).id,(inputBlock b).name⟩

/-- Caller cancellation is sampled again by step after reading the iterator.
    A synchronous append/settlement failure or a failed limit lookup prevents entry. -/
def batch (t : DshSdkEvents.Trace) (callerAborted settled limitRead : Bool) : Option (List Value) :=
  let s := consume t.chunks
  if t.ending = .returned ∧ callerAborted = false then
    (chunkJournal s .complete).bind fun (body,_) =>
      let calls := toolBlocks body
      if settled ∧ Pure.dsdTruncated (kind s) = false ∧ calls ≠ [] ∧ limitRead then some calls else none
  else none

theorem batch_iff (t : DshSdkEvents.Trace) (a settled lim : Bool) (calls : List Value) :
    batch t a settled lim = some calls ↔
    t.ending = .returned ∧ a = false ∧ settled = true ∧ lim = true ∧
    kind (consume t.chunks) ≠ "max-tokens" ∧ calls ≠ [] ∧
    ∃ body metadata, chunkJournal (consume t.chunks) .complete = some (body,metadata) ∧
      toolBlocks body = calls := by
  by_cases live : t.ending = .returned ∧ a = false
  · cases j : chunkJournal (consume t.chunks) .complete with
    | none => simp [batch,Pure.dsdTruncated,live,j]
    | some pair =>
      obtain ⟨b,m⟩ := pair
      by_cases ok : settled = true ∧ kind (consume t.chunks) ≠ "max-tokens" ∧ toolBlocks b ≠ [] ∧ lim = true
      · simp [batch,Pure.dsdTruncated,live,j,ok]
        grind
      · simp [batch,Pure.dsdTruncated,live,j,ok]
        grind
  · simp [batch,live]
    tauto

private theorem journal_unique (s : State) (body : List Value) (m : Value)
    (h : chunkJournal s .complete = some (body,m)) :
    ((toolBlocks body).map (fun b => (entryCall b).id)).Nodup := by
  obtain ⟨bs,_,h⟩ := Option.bind_eq_some_iff.mp h
  by_cases dup : duplicate (DshReplayWriter.selected (kind s) bs) = true
  · simp [committedBody,dup] at h
  · have eq : DshReplayWriter.selected (kind s) bs = body := by
      cases err : kind s == "error" <;> cases abort : kind s == "aborted" <;>
        simp_all [committedBody]
    rw [←eq]
    have tag (b : Value) : Pure.dsdTool (stringVal (b.get "type")) = (stringVal (b.get "type") == "tool-call") := by
      by_cases yes : stringVal (b.get "type") = "tool-call" <;> simp [Pure.dsdTool,yes]
    simpa [duplicate,toolBlocks,entryCall,inputBlock,tag] using dup

theorem selected_batch_iff (t : DshSdkEvents.Trace) (a settled lim : Bool) (calls : List Value)
    (sent : batch t a settled lim = some calls) (r : ExecutorEntry.Registry) (path : List Nat)
    (p : ExecutorEntry.Instance) :
    ExecutorEntry.entry r path (calls.map entryCall) = some p ↔ ExecutorEntry.selected r path = some p := by
  obtain ⟨_,_,_,_,_,_,body,metadata,j,rfl⟩ := (batch_iff ..).mp sent
  simp [ExecutorEntry.entry_iff,List.map_map,Function.comp_def,journal_unique _ _ _ j]

theorem bad_arguments_no_batch (cfg : Config) (fs : List Frame) (m : Value) (tail : List Event)
    (bad : (fs.findSome? issue).isSome = true) (aborted settled limitRead : Bool) :
    batch (drive cfg eof {} (fs.map Event.frame ++ .done m::tail)) aborted settled limitRead = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro calls got
  obtain ⟨ended,_,_,_,_,nonempty,body,metadata,j,eq⟩ := (batch_iff ..).mp got
  have all := bad_arguments_no_tool_message cfg fs m tail bad body metadata (by simpa [ended,exitOf] using j)
  have noCalls : toolBlocks body = [] := by
    apply List.filter_eq_nil_iff.mpr
    simpa [Pure.dsdTool] using all
  exact nonempty (eq ▸ noCalls)

/-- Preparation can stop after any prefix. Its arguments still come from the
    committed call blocks, in order, for arbitrary scheduler observations. -/
theorem prepared_prefix (t : DshSdkEvents.Trace) (a settled lim : Bool) (calls : List Value)
    (sent : batch t a settled lim = some calls) (ticks : List BatchAdmission.Tick)
    (parse : String → Option α) (empty : α) (text : String → α)
    (agent tools : Option Nat) (signal : Nat) :
    ∃ body metadata, chunkJournal (consume t.chunks) .complete = some (body,metadata) ∧
    ∃ k ≤ calls.length,
      let planned := ((toolBlocks body).map inputBlock).map (BatchAdmission.inputOf parse empty text agent tools signal)
      (((BatchAdmission.run calls.length (.choose 0) ticks).2.filterMap BatchAdmission.prep).filterMap
        (fun i => planned[i]?)) = planned.take k := by
  obtain ⟨_,_,_,_,_,_,body,metadata,j,rfl⟩ := (batch_iff ..).mp sent
  refine ⟨body,metadata,j,?_⟩
  simpa only [List.length_map] using (BatchAdmission.prepared_inputs_exact
    ((toolBlocks body).map inputBlock) ticks parse empty text agent tools signal)

private theorem collected_mem (f : String → Option Value) (xs : List String) (ys : List Value)
    (collected : xs.mapM f = some ys) (i : String) (b : Value) (mem : i ∈ xs)
    (atKey : f i = some b) : b ∈ ys := by
  induction xs generalizing ys with
  | nil => simp at mem
  | cons x xs ih =>
    simp only [List.mapM_cons] at collected
    cases one : f x with
    | none => simp [one] at collected
    | some v =>
      cases rest : xs.mapM f with
      | none => simp [one,rest] at collected
      | some vs =>
        have eq : v::vs = ys := by simpa [one,rest] using collected
        subst ys
        rcases List.mem_cons.mp mem with rfl|tail
        · simp_all
        · exact List.mem_cons_of_mem _ (ih vs rest tail)

/-- The first valid close at a previously unclosed index fixes the entire block in
    any resulting nontruncated public batch, even across later events at that index. -/
theorem sdk_closed_call_forwarded (cfg : Config) (before : List Frame) (i : String) (c : Value)
    (tail : List Event) (a settled lim : Bool) (calls : List Value)
    (valid : DshReplayEnvelope.defined (c.get "argumentsError") = false)
    (unclosed : ((consume (chunksBefore {} before)).cells i).bind Slot.closed = none) :
    let t := drive cfg eof {} (before.map Event.frame ++ .frame (.toolEnd i c)::tail)
    let b := Value.obj [("type",.str "tool-call"),("id",c.get "id"),("name",c.get "name"),
                        ("arguments",.str (jsText (c.get "arguments")))]
    batch t a settled lim = some calls → b ∈ calls := by
  intro t b sent
  let rest := drive cfg eof (remember (cached {} before) (.toolEnd i c)) tail
  have chunks : t.chunks = chunksBefore {} before ++ .part i (.close b)::rest.chunks := by
    simp [t,preterminal,drive,emitted,valid,prepend,rest,b]
  have rendered : ((consume t.chunks).cells i).bind (render i) = some b := by
    rw [chunks]
    simpa only [consume,List.foldl_append] using first_close_wins rest.chunks _ i b unclosed
  have inOrder : i ∈ (consume t.chunks).order := by
    apply ((consistent t.chunks).2 i).mpr
    cases h : (consume t.chunks).cells i <;> simp_all
  obtain ⟨_,_,_,_,notMax,_,body,metadata,j,eq⟩ := (batch_iff ..).mp sent
  obtain ⟨bs,all,h⟩ := Option.bind_eq_some_iff.mp j
  have inside := collected_mem _ _ bs all i b inOrder rendered
  have bodyEq : DshReplayWriter.selected (kind (consume t.chunks)) bs = body := by
    simp only [committedBody] at h
    split at h
    · cases h
    · exact (Prod.mk.inj (Option.some.inj h)).1
  have kept : b ∈ body := by
    rw [←bodyEq]
    exact List.mem_filter.mpr ⟨inside,by simp [keep,Pure.drwKeep,notMax]⟩
  rw [←eq]
  exact List.mem_filter.mpr ⟨kept,by rfl⟩

/-- Policy observations are indexed by the actual prepared call, including its parsed arguments. -/
structure Decision where
  gate : String
  question : Approval.Question
  stages : Approval.Stages

def atBody (r : ExecutorEntry.Registry) (path : List Nat) (calls : List Value) (i : Nat)
    (prepare : BatchAdmission.Block → BatchAdmission.PreparedInput α)
    (policy : BatchAdmission.PreparedInput α → Decision) := do
  let block ← calls[i]?
  let input := prepare (inputBlock block)
  let d := policy input
  let provider ← ExecutorEntry.rootBody r path (calls.map entryCall) i d.gate d.question d.stages
  return (provider,input)

/-- From the SDK stream to a scheduled position. Every native body admitted at
    that position carries the ID, name and parse of the raw arguments from the
    same tool block in the committed assistant message. -/
theorem sdk_body_authorized (cfg : Config) (events : List Event) (a settled lim : Bool)
    (r : ExecutorEntry.Registry) (path : List Nat) (i : Nat) (p : ExecutorEntry.Instance)
    (parse : String → Option α) (empty : α) (text : String → α)
    (agent toolSet : Option Nat) (signal : Nat)
    (policy : BatchAdmission.PreparedInput α → Decision) (out : BatchAdmission.PreparedInput α) :
    let t := drive cfg eof {} events
    let prepare := BatchAdmission.inputOf parse empty text agent toolSet signal
    (batch t a settled lim >>= fun calls => atBody r path calls i prepare policy) = some (p,out) →
      ∃ body metadata block, chunkJournal (consume t.chunks) .complete = some (body,metadata) ∧
        (toolBlocks body)[i]? = some block ∧ out = prepare (inputBlock block) ∧
        ExecutorEntry.selected r path = some p ∧
        ((policy out).gate = "allow" ∨ (policy out).gate = "ask" ∧ Approval.accepted (policy out).question) ∧
        Approval.runnable (policy out).stages := by
  dsimp only
  intro h
  obtain ⟨calls,sent,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,_,_,_,_,body,metadata,j,rfl⟩ := (batch_iff ..).mp sent
  obtain ⟨block,pos,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨provider,entered,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨_,chosen,_,allowed,ready⟩ := (ExecutorEntry.public_body_iff ..).mp entered
  exact ⟨body,metadata,block,j,pos,rfl,chosen,allowed,ready⟩

end HarnessSecurity.DshSdkDispatch
