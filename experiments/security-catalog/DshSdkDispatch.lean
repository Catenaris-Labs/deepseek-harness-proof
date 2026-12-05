import DshSdkEvents
import BatchAdmission
import EventFeed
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

/-- Consume already-decoded Web answers for one registered gateway event.
    Only the value resolved by that instance supplies the native ask decision. -/
def onReply (r : ExecutorEntry.Registry) (path : List Nat) (calls : List Value) (i : Nat)
    (prepare : BatchAdmission.Block → BatchAdmission.PreparedInput α)
    (q : Approval.Question) (st : Approval.Stages) : Option Replies.Answer →
    Option (ExecutorEntry.Instance × BatchAdmission.PreparedInput α)
  | some (.result raw) => atBody r path calls i prepare (fun _ => ⟨"ask",{q with raw},st⟩)
  | _ => none

private theorem ask_at_iff (r : ExecutorEntry.Registry) (path : List Nat) (calls : List Value) (i : Nat)
    (prepare : BatchAdmission.Block → BatchAdmission.PreparedInput α) (q : Approval.Question)
    (st : Approval.Stages) (p : ExecutorEntry.Instance) (out : BatchAdmission.PreparedInput α)
    (ans : Option Replies.Answer) :
    onReply r path calls i prepare q st ans = some (p,out) ↔
    ans = some (.result "allowed-once") ∧ Approval.accepted {q with raw := "allowed-once"} ∧
    Approval.runnable st ∧ ExecutorEntry.entry r path (calls.map entryCall) = some p ∧
    ∃ b, calls[i]? = some b ∧ (p.kind ≠ .ptc ∨ (entryCall b).name = "run_code") ∧
      prepare (inputBlock b) = out := by
  cases ans with
  | none => simp [onReply]
  | some a =>
    cases a with
    | next | rejected => simp [onReply]
    | result raw =>
      cases pos : calls[i]? with
      | none => simp [onReply,atBody,pos]
      | some b =>
        have slot : (calls.map entryCall)[i]? = some (entryCall b) := by simp [pos]
        have paired (m : Option ExecutorEntry.Instance) :
            (m.bind fun v => some (v,prepare (inputBlock b))) = some (p,out) ↔
            m = some p ∧ prepare (inputBlock b) = out := by cases m <;> simp
        simp [onReply,atBody,pos,paired,ExecutorEntry.public_body_iff,ExecutorEntry.entry_iff,slot,Approval.accepted]
        grind

def remaining (key : String) (p : Replies.Pending) (xs : List (Replies.Wire × Replies.Answer)) :=
  xs.foldl (fun live (w,a) => (Replies.step key live w a).1) p

/-- The asynchronous continuation retains the originally scheduled call while
    the gateway removes answered deliveries from its pending object. -/
def webEntries (key : String) (f : Option Replies.Answer → Option β) :
    Replies.Pending → List (Replies.Wire × Replies.Answer) → List β
  | _,[] => []
  | p,(w,a)::xs =>
    let (live,ans) := Replies.step key p w a
    (f ans).toList ++ webEntries key f live xs

private theorem entry_position (key : String) (f : Option Replies.Answer → Option β)
    (p : Replies.Pending) (xs : List (Replies.Wire × Replies.Answer)) (v : β) :
    v ∈ webEntries key f p xs ↔ ∃ pre w a post, xs = pre ++ (w,a)::post ∧
      f (Replies.step key (remaining key p pre) w a).2 = some v := by
  induction xs generalizing p with
  | nil => simp [webEntries]
  | cons hd xs ih =>
    rcases hd with ⟨w,a⟩
    simp only [webEntries,List.mem_append,Option.mem_toList,ih]
    constructor
    · rintro (now|⟨pre,u,b,post,eq,later⟩)
      · exact ⟨[],w,a,xs,rfl,now⟩
      · exact ⟨(w,a)::pre,u,b,post,by simp [eq],later⟩
    · rintro ⟨pre,u,b,post,eq,hit⟩
      cases pre with
      | nil => cases eq; exact Or.inl hit
      | cons h hs =>
        cases eq
        exact Or.inr ⟨hs,u,b,post,rfl,hit⟩

private theorem entry_budget (key : String) (f : Option Replies.Answer → Option β) (absent : f none = none)
    (p : Replies.Pending) (xs : List (Replies.Wire × Replies.Answer)) :
    (webEntries key f p xs).length ≤ Replies.completions key xs p := by
  induction xs generalizing p with
  | nil => simp [webEntries,Replies.completions]
  | cons hd xs ih =>
    rcases hd with ⟨w,a⟩
    simp only [webEntries,Replies.completions,List.length_append]
    apply Nat.add_le_add _ (ih _)
    cases h : (Replies.step key p w a).2 with
    | none => simp [absent]
    | some v => cases f (some v) <;> simp

def sdkAsk (cfg : Config) (events : List Event) (aborted settled lim : Bool) (key : String)
    (pending : Replies.Pending) (xs : List (Replies.Wire × Replies.Answer))
    (r : ExecutorEntry.Registry) (path : List Nat) (i : Nat)
    (prepare : BatchAdmission.Block → BatchAdmission.PreparedInput α)
    (q : Approval.Question) (st : Approval.Stages) :=
  ((batch (drive cfg eof {} events) aborted settled lim).toList).flatMap fun calls =>
    webEntries key (onReply r path calls i prepare q st) pending xs

/-- Necessary and sufficient conditions for the scheduled ask, including the
    position of the consumed reply, the exact surviving delivery and the
    committed SDK-derived input. The initial pending set is for this one registration. -/
theorem sdk_ask_iff (cfg : Config) (events : List Event) (aborted settled lim : Bool) (key : String)
    (pending : Replies.Pending) (xs : List (Replies.Wire × Replies.Answer))
    (r : ExecutorEntry.Registry) (path : List Nat) (i : Nat)
    (parse : String → Option α) (empty : α) (text : String → α) (agent tools : Option Nat) (signal : Nat)
    (q : Approval.Question) (st : Approval.Stages) (p : ExecutorEntry.Instance) (out : BatchAdmission.PreparedInput α) :
    let prepare := BatchAdmission.inputOf parse empty text agent tools signal
    let t := drive cfg eof {} events
    (p,out) ∈ sdkAsk cfg events aborted settled lim key pending xs r path i prepare q st ↔
      ∃ calls body metadata b pre w a post clients,
        batch t aborted settled lim = some calls ∧ chunkJournal (consume t.chunks) .complete = some (body,metadata) ∧
        toolBlocks body = calls ∧ calls[i]? = some b ∧ prepare (inputBlock b) = out ∧
        xs = pre ++ (w,a)::post ∧ remaining key pending pre = some clients ∧ w.client ∈ clients ∧
        w.aborted = false ∧ w.interactions = "answer" ∧ w.kind = "owner" ∧ w.streamOwner = some w.peer ∧
        key = w.eventId ∧ a = .result "allowed-once" ∧ Approval.accepted {q with raw := "allowed-once"} ∧
        Approval.runnable st ∧ ExecutorEntry.selected r path = some p ∧
        (p.kind ≠ .ptc ∨ (entryCall b).name = "run_code") := by
  dsimp only
  simp only [sdkAsk,List.mem_flatMap,Option.mem_toList,entry_position,ask_at_iff,Replies.accepted_value_iff]
  constructor
  · rintro ⟨calls,sent,pre,w,a,post,split,⟨live,mode,owner,stream,id,⟨cs,pendingAt,delivered⟩,yes⟩,accepted,ready,chosen,b,pos,ptc,args⟩
    obtain ⟨_,_,_,_,_,_,body,metadata,j,filtered⟩ := (batch_iff ..).mp sent
    exact ⟨calls,body,metadata,b,pre,w,a,post,cs,sent,j,filtered,pos,args,split,pendingAt,delivered,
      live,mode,owner,stream,id,yes,accepted,ready,(selected_batch_iff _ _ _ _ calls sent ..).mp chosen,ptc⟩
  · rintro ⟨calls,_,_,b,pre,w,a,post,cs,sent,_,_,pos,args,split,pendingAt,delivered,
      live,mode,owner,stream,id,yes,accepted,ready,chosen,ptc⟩
    exact ⟨calls,sent,pre,w,a,post,split,⟨live,mode,owner,stream,id,⟨cs,pendingAt,delivered⟩,yes⟩,
      accepted,ready,(selected_batch_iff _ _ _ _ calls sent ..).mpr chosen,b,pos,ptc,args⟩

theorem sdk_ask_once (cfg : Config) (events : List Event) (aborted settled lim : Bool) (key : String)
    (pending : Replies.Pending) (xs : List (Replies.Wire × Replies.Answer))
    (r : ExecutorEntry.Registry) (path : List Nat) (i : Nat)
    (prepare : BatchAdmission.Block → BatchAdmission.PreparedInput α) (q : Approval.Question) (st : Approval.Stages) :
    (sdkAsk cfg events aborted settled lim key pending xs r path i prepare q st).length ≤ 1 := by
  unfold sdkAsk
  cases h : batch (drive cfg eof {} events) aborted settled lim with
  | none => simp
  | some calls =>
    simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact (entry_budget _ _ rfl _ _).trans
      ((Replies.one_completion_per_registration key xs pending).trans (by split <;> decide))

/-- Initial delivery on successful registration to the current subscriptions;
    the Nat labels name stream objects, independently of their public client IDs. -/
def initialDeliveries (clients : List (Nat × EventFeed.Client)) : Replies.Pending :=
  some ((clients.filter fun c => c.2.answers).map Prod.fst)

private theorem remaining_subset (key : String) (p : Replies.Pending) (xs : List (Replies.Wire × Replies.Answer)) :
    ∀ cs, remaining key p xs = some cs → ∃ init, p = some init ∧ cs ⊆ init := by
  induction xs generalizing p with
  | nil => intro cs eq; exact ⟨cs,eq,by rfl⟩
  | cons pair xs ih =>
    obtain ⟨w,a⟩ := pair
    intro cs endState
    obtain ⟨mid,changed,sub⟩ := ih _ cs endState
    cases p with
    | none => simp [Replies.step] at changed
    | some init =>
      suffices rest : mid ⊆ init from ⟨init,rfl,fun _ mem => rest (sub mem)⟩
      simp only [Replies.step] at changed
      split at changed
      · cases a <;> simp_all
        split at changed <;> simp_all
        intro x hx
        grind
      · simp_all

theorem sdk_ask_delivered (cfg : Config) (events : List Event) (aborted settled lim : Bool) (key : String)
    (clients : List (Nat × EventFeed.Client)) (xs : List (Replies.Wire × Replies.Answer))
    (r : ExecutorEntry.Registry) (path : List Nat) (i : Nat)
    (parse : String → Option α) (empty : α) (text : String → α) (agent tools : Option Nat) (signal : Nat)
    (q : Approval.Question) (st : Approval.Stages) (p : ExecutorEntry.Instance) (out : BatchAdmission.PreparedInput α)
    (entered : (p,out) ∈ sdkAsk cfg events aborted settled lim key (initialDeliveries clients) xs r path i
      (BatchAdmission.inputOf parse empty text agent tools signal) q st) :
    ∃ w c, (w,Replies.Answer.result "allowed-once") ∈ xs ∧ (w.client,c) ∈ clients ∧ c.answers = true ∧
      w.eventId = key ∧ w.streamOwner = some w.peer ∧ w.kind = "owner" ∧ w.interactions = "answer" ∧ w.aborted = false ∧
      ∃ body metadata b, chunkJournal (consume (drive cfg eof {} events).chunks) .complete = some (body,metadata) ∧
        (toolBlocks body)[i]? = some b ∧ BatchAdmission.inputOf parse empty text agent tools signal (inputBlock b) = out := by
  obtain ⟨calls,body,metadata,b,pre,w,a,post,cs,_,placed,filtered,pos,args,split,pendingAt,delivered,live,mode,owner,stream,id,yes,_⟩ :=
    (sdk_ask_iff ..).mp entered
  obtain ⟨init,eq,sub⟩ := remaining_subset _ _ _ _ pendingAt
  have eligible := sub delivered
  simp only [initialDeliveries,Option.some.injEq] at eq
  rw [←eq] at eligible
  obtain ⟨⟨k,c⟩,member,rfl⟩ := List.mem_map.mp eligible
  obtain ⟨member,answers⟩ := List.mem_filter.mp member
  exact ⟨w,c,by simp [split,yes],member,answers,id.symm,stream,owner,mode,live,body,metadata,b,placed,filtered.symm ▸ pos,args⟩

/-- The result RPC supplies a public stream ID. Peer identity and authority
    come from the authenticated caller context passed separately to dispatchRpc. -/
structure Submission where
  clientId : String
  eventId : String
  caller : Nat
  kind : String
  interactions : String
  aborted : Bool
  answer : Replies.Answer

def resolveReply (clients : List (Nat × EventFeed.Client)) (s : Submission) := do
  let (object,c) ← clients.find? (fun (p : Nat × EventFeed.Client) => p.2.id == s.clientId)
  return ((⟨s.kind,s.interactions,s.aborted,some c.peer,s.caller,object,s.eventId⟩ : Replies.Wire),s.answer)

def sdkWebAsk (cfg : Config) (events : List Event) (aborted settled lim : Bool) (key : String)
    (clients : List (Nat × EventFeed.Client)) (submissions : List Submission)
    (r : ExecutorEntry.Registry) (path : List Nat) (i : Nat)
    (prepare : BatchAdmission.Block → BatchAdmission.PreparedInput α)
    (q : Approval.Question) (st : Approval.Stages) :=
  sdkAsk cfg events aborted settled lim key (initialDeliveries clients) (submissions.filterMap (resolveReply clients))
    r path i prepare q st

/-- During an unchanged client registry, a successful reply came from the
    very peer owning the answering subscription found by the supplied public
    stream ID. The initially delivered stream is identified by object identity. -/
theorem sdk_web_stream_owner (cfg : Config) (events : List Event) (aborted settled lim : Bool) (key : String)
    (clients : List (Nat × EventFeed.Client)) (submissions : List Submission)
    (distinct : ∀ k c d, (k,c) ∈ clients → (k,d) ∈ clients → c = d)
    (r : ExecutorEntry.Registry) (path : List Nat) (i : Nat)
    (parse : String → Option α) (empty : α) (text : String → α) (agent tools : Option Nat) (signal : Nat)
    (q : Approval.Question) (st : Approval.Stages) (p : ExecutorEntry.Instance) (out : BatchAdmission.PreparedInput α)
    (entered : (p,out) ∈ sdkWebAsk cfg events aborted settled lim key clients submissions r path i
      (BatchAdmission.inputOf parse empty text agent tools signal) q st) :
    ∃ s ∈ submissions, ∃ k c, (k,c) ∈ clients ∧ c.answers = true ∧
      clients.find? (fun pair => pair.2.id == s.clientId) = some (k,c) ∧
      s.clientId = c.id ∧ s.caller = c.peer ∧ s.kind = "owner" ∧ s.eventId = key ∧ s.answer = .result "allowed-once" ∧ s.interactions = "answer" ∧ s.aborted = false ∧
      ∃ body metadata b, chunkJournal (consume (drive cfg eof {} events).chunks) .complete = some (body,metadata) ∧
        (toolBlocks body)[i]? = some b ∧ BatchAdmission.inputOf parse empty text agent tools signal (inputBlock b) = out := by
  obtain ⟨w,c,mem,eligible,answers,keyEq,peerEq,owner,mode,live,origin⟩ :=
    sdk_ask_delivered cfg events aborted settled lim key clients _ r path i parse empty text agent tools signal q st p out entered
  obtain ⟨s,hs,resolved⟩ := List.mem_filterMap.mp mem
  unfold resolveReply at resolved
  obtain ⟨⟨k,d⟩,found,eq⟩ := Option.bind_eq_some_iff.mp resolved
  obtain ⟨wireEq,ansEq⟩ := Prod.mk.inj (Option.some.inj eq)
  subst w
  have actual := List.mem_of_find?_eq_some found
  have agrees := distinct k c d eligible actual
  subst d
  have name : c.id = s.clientId := by simpa using List.find?_some found
  exact ⟨s,hs,k,c,eligible,answers,found,name.symm,(Option.some.inj peerEq).symm,owner,keyEq,ansEq,mode,live,origin⟩

end HarnessSecurity.DshSdkDispatch
