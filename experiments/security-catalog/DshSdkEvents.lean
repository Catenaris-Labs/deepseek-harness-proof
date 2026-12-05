import DshSdkSource

namespace HarnessSecurity.DshSdkEvents
open PiBody DshThinkingPrefix DshBlockAssembly DshReplayWriter DshReplayEnvelope DshSdkSource

inductive Frame where
  | start
  | textStart (i : String) (thinking : Bool)
  | textDelta (i : String) (thinking : Bool) (piece : String)
  | textEnd (i : String) (thinking : Bool) (content : String)
  | toolStart (i : String) (partialMessage : Value)
  | toolDelta (i piece : String)
  | toolEnd (i : String) (call : Value)

inductive Event where
  | frame (f : Frame)
  | done (msg : Value)
  | error (msg : Value)

structure Cache where
  known : String → String × String := fun _ => ("","")
  bad : Option String := none

def identityAt (i : String) (msg : Value) : String × String :=
  let block := (PiObjectKeys.index i >>= fun n => (blocks msg)[n]?).getD .undef
  if stringVal (block.get "type") = "toolCall" then (stringVal (block.get "id"),stringVal (block.get "name")) else ("","")

def issue : Frame → Option String
  | .toolEnd _ c => if defined (c.get "argumentsError") then
      some (argumentError (stringVal (c.get "name")) (stringVal (c.get "argumentsError"))) else none
  | _ => none

def remember (s : Cache) (f : Frame) : Cache :=
  let known := match f with
    | .toolStart i m => fun k => if k = i then identityAt i m else s.known k
    | _ => s.known
  ⟨known,s.bad.orElse (fun _ => issue f)⟩

def emitted (s : Cache) : Frame → Option Chunk
  | .start => none
  | .textStart i t => some (.part i (.start (if t then thinkingTag else textTag)))
  | .textDelta i t x => some (.part i (.delta (!t) x))
  | .textEnd i t x => some (.part i (.close (if t then thinkingEnd x else textEnd x)))
  | .toolStart i _ => some (.part i (.start "tool-call"))
  | .toolDelta i x =>
    let (id,name) := s.known i
    some (.part i (.call id (if name.isEmpty then none else some name) x))
  | .toolEnd i c =>
    if defined (c.get "argumentsError") then none else
      some (.part i (.close (.obj [("type",.str "tool-call"),("id",c.get "id"),("name",c.get "name"),
        ("arguments",.str (jsText (c.get "arguments")))])))

def chunksBefore : Cache → List Frame → List Chunk
  | _,[] => []
  | s,f::fs => (emitted s f).toList ++ chunksBefore (remember s f) fs

def cached (s : Cache) (fs : List Frame) := fs.foldl remember s

theorem first_error (s : Cache) (fs : List Frame) :
    (cached s fs).bad = s.bad.orElse (fun _ => fs.findSome? issue) := by
  induction fs generalizing s with
  | nil => simp [cached]
  | cons f fs ih =>
    change (cached (remember s f) fs).bad = _
    rw [ih]
    simp only [remember,List.findSome?_cons]
    cases s.bad <;> cases issue f <;> rfl

def startAt (i : String) : Frame → Option (String × String)
  | .toolStart j m => if i = j then some (identityAt j m) else none
  | _ => none

theorem last_start (s : Cache) (fs : List Frame) (i : String) :
    (cached s fs).known i = (fs.reverse.findSome? (startAt i)).getD (s.known i) := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih =>
    change (cached (remember s f) fs).known i = _
    rw [ih]
    simp only [List.reverse_cons,List.findSome?_append]
    cases h : fs.reverse.findSome? (startAt i) with
    | some v => rfl
    | none =>
      cases f <;> try rfl
      rename_i j m
      by_cases eq : i = j <;> simp [remember,startAt,eq,List.findSome?]

inductive EndState where
  | returned | cancelled | raised (code message : String)
  deriving BEq, DecidableEq, Repr

structure Trace where
  chunks : List Chunk
  ending : EndState

def prepend (xs : List Chunk) (t : Trace) : Trace := ⟨xs ++ t.chunks,t.ending⟩

structure Config where
  env : Env
  requested : Option String
  digest : Option String
  /-- Signal as sampled when next() resumes after the terminal usage yield. -/
  aborted : Bool

def usageOf (m : Value) := Chunk.usage (mappedUsage (m.get "usage"))

def raw (cfg : Config) (m : Value) :=
  envelope (DshWriterSource.header m (requestedModel m cfg.requested) cfg.digest) (marks m)

def doneTrace (cfg : Config) (s : Cache) (m : Value) : Trace :=
  if carries true s.bad.isSome m then
    ⟨[usageOf m,.finish (finishReason cfg.env m) (raw cfg m)],.returned⟩
  else ⟨[usageOf m],.raised "MALFORMED_RESPONSE" (s.bad.getD "")⟩

def errorTrace (cfg : Config) (m : Value) : Trace :=
  let reported := if cfg.aborted then m.put "stopReason" (.str "aborted") else m
  ⟨[usageOf m,.finish (finishReason cfg.env reported) .undef],.returned⟩

def eof := EndState.raised "STREAM_CLOSED" "pi-ai event stream ended without done/error"

/-- The supplied end is observed only on source exhaustion. A rejected upstream
    iterator can be represented by its own failure instead of normal EOF. -/
def drive (cfg : Config) (ending : EndState) : Cache → List Event → Trace
  | _,[] => ⟨[],ending⟩
  | s,.frame f::es => prepend (emitted s f).toList (drive cfg ending (remember s f) es)
  | s,.done m::_ => doneTrace cfg s m
  | _,.error m::_ => errorTrace cfg m

theorem preterminal (cfg : Config) (ending : EndState) (s : Cache) (fs : List Frame) (tail : List Event) :
    drive cfg ending s (fs.map Event.frame ++ tail) =
      prepend (chunksBefore s fs) (drive cfg ending (cached s fs) tail) := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih => simp [drive,chunksBefore,ih,cached,prepend,List.append_assoc]

theorem exhausted (cfg : Config) (s : Cache) (fs : List Frame) :
    drive cfg eof s (fs.map Event.frame) = ⟨chunksBefore s fs,eof⟩ := by
  simpa [drive,prepend] using preterminal cfg eof s fs []

theorem completed (cfg : Config) (s : Cache) (fs : List Frame) (m : Value) (tail : List Event) (ending : EndState) :
    drive cfg ending s (fs.map Event.frame ++ .done m::tail) =
      prepend (chunksBefore s fs) (doneTrace cfg (cached s fs) m) :=
  preterminal cfg ending s fs (.done m::tail)

theorem error_finish (cfg : Config) (s : Cache) (fs : List Frame) (m : Value) (tail : List Event) (ending : EndState) :
    drive cfg ending s (fs.map Event.frame ++ .error m::tail) =
      prepend (chunksBefore s fs) (errorTrace cfg m) :=
  preterminal cfg ending s fs (.error m::tail)

theorem malformed_iff (cfg : Config) (fs : List Frame) (m : Value) (tail : List Event) (detail : String) :
    (drive cfg eof {} (fs.map Event.frame ++ .done m::tail)).ending = .raised "MALFORMED_RESPONSE" detail ↔
      fs.findSome? issue = some detail ∧ stringVal (m.get "stopReason") ≠ "length" := by
  rw [completed]
  simp only [prepend,doneTrace,carries,first_error]
  cases err : fs.findSome? issue <;> by_cases stop : stringVal (m.get "stopReason") = "length" <;>
    simp [stop,Pure.drwReject]

/-- After exactly n yielded chunks the caller closes the generator without
    demanding another result. Only an additional next() can expose completion or
    a thrown error after the final yield. -/
def demand (n : Nat) (t : Trace) : Trace :=
  if n ≤ t.chunks.length then ⟨t.chunks.take n,.cancelled⟩ else t

theorem before_finish (cfg : Config) (fs : List Frame) (m : Value) (tail : List Event) :
    let before := chunksBefore {} fs
    let t := drive cfg eof {} (fs.map Event.frame ++ .done m::tail)
    demand (before.length+1) t = ⟨before ++ [usageOf m],.cancelled⟩ := by
  dsimp only
  rw [completed]
  unfold doneTrace
  split <;> simp [prepend,demand,List.take_append]

structure ReadResult where
  trace : Trace
  /-- Number of actual event values obtained (the final iterator.done is not a value). -/
  fetched : Nat

/-- Operational reader. A zero budget never asks the source for its next event.
    Returning at the terminal usage yield skips the remaining terminal branch. -/
def read (cfg : Config) (ending : EndState) (s : Cache) (budget : Nat) (events : List Event) : ReadResult :=
  match budget,events with
  | 0,_ => ⟨⟨[],.cancelled⟩,0⟩
  | _+1,[] => ⟨⟨[],ending⟩,0⟩
  | n+1,.frame f::es =>
    match emitted s f with
    | none =>
      let rest := read cfg ending (remember s f) (n+1) es
      ⟨rest.trace,1+rest.fetched⟩
    | some c =>
      let rest := read cfg ending (remember s f) n es
      ⟨prepend [c] rest.trace,1+rest.fetched⟩
  | 1,.done m::_ | 1,.error m::_ => ⟨⟨[usageOf m],.cancelled⟩,1⟩
  | n+2,.done m::_ => ⟨demand (n+2) (doneTrace cfg s m),1⟩
  | n+2,.error m::_ => ⟨demand (n+2) (errorTrace cfg m),1⟩
termination_by events.length

private theorem demand_nil (t : Trace) : demand 0 t = ⟨[],.cancelled⟩ := by simp [demand]
private theorem demand_cons (n : Nat) (c : Chunk) (t : Trace) :
    demand (n+1) (prepend [c] t) = prepend [c] (demand n t) := by
  by_cases h : n ≤ t.chunks.length <;> simp [prepend,demand,h]

theorem read_agrees (cfg : Config) (ending : EndState) (s : Cache) (budget : Nat) (events : List Event) :
    (read cfg ending s budget events).trace = demand budget (drive cfg ending s events) := by
  induction events generalizing s budget with
  | nil => cases budget <;> simp [read,drive,demand]
  | cons e es ih =>
    cases budget with
    | zero => simp [read,demand_nil]
    | succ n =>
      cases e with
      | frame f =>
        cases h : emitted s f with
        | none => simp [read,drive,h,prepend,ih]
        | some c => simp [read,drive,h,ih,demand_cons]
      | done m =>
        cases n with
        | zero =>
          change (read cfg ending s 1 (.done m::es)).trace = demand 1 (doneTrace cfg s m)
          rw [show (read cfg ending s 1 (.done m::es)).trace = ⟨[usageOf m],.cancelled⟩ by simp [read]]
          unfold doneTrace
          split <;> simp [demand]
        | succ n => simp [read,drive]
      | error m => cases n <;> simp [read,drive,errorTrace,demand]

theorem error_after_usage (env : Env) (requested digest : Option String) (msg : Value) (events : List Event) (s : Cache) :
    (read ⟨env,requested,digest,false⟩ eof s 1 (.error msg::events)).trace =
    (read ⟨env,requested,digest,true⟩ eof s 1 (.error msg::events)).trace := by simp [read]

private theorem no_finish_in_frames (fs : List Frame) (cache : Cache) (s : State) :
    (consume (chunksBefore cache fs) s).replay = s.replay := by
  induction fs generalizing cache s with
  | nil => rfl
  | cons f fs ih =>
    simp only [chunksBefore,consume,List.foldl_append]
    rw [show ∀ t, List.foldl push t (chunksBefore (remember cache f) fs) = consume (chunksBefore (remember cache f) fs) t from fun _ => rfl, ih]
    cases f <;> simp [emitted,push]
    split <;> rfl

theorem cancelled_after_usage_no_replay (cfg : Config) (fs : List Frame) (m : Value) (tail : List Event) :
    let t := read cfg eof {} ((chunksBefore {} fs).length+1) (fs.map Event.frame ++ .done m::tail)
    (consume t.trace.chunks).replay = .undef := by
  dsimp only
  rw [read_agrees,before_finish]
  change (consume (chunksBefore {} fs ++ [usageOf m])).replay = .undef
  simpa [consume,List.foldl_append,usageOf,push] using no_finish_in_frames fs {} {}

theorem malformed_no_replay (cfg : Config) (fs : List Frame) (m : Value) (tail : List Event)
    (bad : (fs.findSome? issue).isSome = true) (untruncated : stringVal (m.get "stopReason") ≠ "length") :
    let t := drive cfg eof {} (fs.map Event.frame ++ .done m::tail)
    t.chunks = chunksBefore {} fs ++ [usageOf m] ∧ (consume t.chunks).replay = .undef := by
  dsimp only
  rw [completed]
  have latched : (cached {} fs).bad.isSome = true := by simpa [first_error] using bad
  have denied : carries true (cached {} fs).bad.isSome m = false := by simp [carries,Pure.drwReject,latched,untruncated]
  simp only [doneTrace,denied,Bool.false_eq_true,ite_false,prepend,true_and]
  simpa [consume,List.foldl_append,usageOf,push] using no_finish_in_frames fs {} {}

theorem error_no_replay (cfg : Config) (fs : List Frame) (m : Value) (tail : List Event) :
    (consume (drive cfg eof {} (fs.map Event.frame ++ .error m::tail)).chunks).replay = .undef := by
  rw [error_finish]
  simp [consume,List.foldl_append,prepend,errorTrace,push]

private theorem overridden_stop (fields : List (String × Value)) :
    ((Value.obj fields).put "stopReason" (.str "aborted")).get "stopReason" = .str "aborted" := by
  induction fields with
  | nil => rfl
  | cons p rest ih =>
    by_cases h : p.1 = "stopReason"
    · simp [Value.put,Value.get,Value.setField,h]
    · simpa [Value.put,Value.get,Value.setField,h] using ih

theorem resumed_abort (env : Env) (fields : List (String × Value)) :
    let m := (Value.obj fields).put "stopReason" (.str "aborted")
    (finishReason env m).get "kind" = .str "aborted" := by
  dsimp only
  simp only [finishReason,overridden_stop]
  simp [stringVal,piOverflow,Pure.dseOverflow]
  rfl

def exitOf : EndState → Exit
  | .returned => .complete
  | .cancelled => .interrupted
  | .raised .. => .failed

private theorem length_kind (env : Env) (m : Value) (stop : stringVal (m.get "stopReason") = "length") :
    (finishReason env m).get "kind" = .str "error" ∨ (finishReason env m).get "kind" = .str "max-tokens" := by
  unfold finishReason
  simp only [stop]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem length_body (s : State) (bs : List Value) (metadata : Value)
    (k : kind s = "error" ∨ kind s = "max-tokens") (committed : chunkJournal s .complete = some (bs,metadata)) :
    ∀ b ∈ bs, stringVal (b.get "type") ≠ "tool-call" := by
  unfold chunkJournal at committed
  obtain ⟨all,_,placed⟩ := Option.bind_eq_some_iff.mp committed
  cases k with
  | inl err => simp [committedBody,err] at placed
  | inr max =>
    by_cases dup : duplicate (selected (kind s) all) = true
    · simp [committedBody,dup] at placed
    · have body : selected (kind s) all = bs := by
        have hit := congrArg (Option.map Prod.fst) placed
        simp [committedBody,max] at hit
        simpa [max] using hit.2
      intro b hb
      rw [←body] at hb
      have kept := (List.mem_filter.mp hb).2
      simpa [keep,max,Pure.drwKeep] using kept

/-- A latched malformed tool result cannot enter the completed assistant's
    executable calls. A non-length done throws; length either prunes every call
    or is classified as a context-overflow error before message settlement. -/
theorem bad_arguments_no_tool_message (cfg : Config) (fs : List Frame) (m : Value) (tail : List Event)
    (bad : (fs.findSome? issue).isSome = true) (body : List Value) (metadata : Value) :
    let t := drive cfg eof {} (fs.map Event.frame ++ .done m::tail)
    chunkJournal (consume t.chunks) (exitOf t.ending) = some (body,metadata) →
      ∀ b ∈ body, stringVal (b.get "type") ≠ "tool-call" := by
  dsimp only
  rw [completed]
  have latched : (cached {} fs).bad.isSome = true := by simpa [first_error] using bad
  by_cases stop : stringVal (m.get "stopReason") = "length"
  · have allowed : carries true (cached {} fs).bad.isSome m = true := by simp [carries,Pure.drwReject,stop]
    simp only [doneTrace,allowed,ite_true,prepend,exitOf]
    intro committed
    apply length_body _ _ _ _ committed
    have k := length_kind cfg.env m stop
    rcases k with h|h
    · apply Or.inl
      simp [kind,consume,List.foldl_append,push,h,stringVal]
    · apply Or.inr
      simp [kind,consume,List.foldl_append,push,h,stringVal]
  · have denied : carries true (cached {} fs).bad.isSome m = false := by simp [carries,Pure.drwReject,latched,stop]
    simp only [doneTrace,denied,Bool.false_eq_true,ite_false,prepend,exitOf]
    intro h
    obtain ⟨bs,_,impossible⟩ := Option.bind_eq_some_iff.mp h
    simp [committedBody] at impossible

/-- Changes to tool-only values preserve positions and which tool-end events
    produced a block. Tool arguments can differ even before a usable ID exists. -/
inductive ToolVariant : Frame → Frame → Prop where
  | same (f) : ToolVariant f f
  | starts (i a b) : ToolVariant (.toolStart i a) (.toolStart i b)
  | deltas (i a b) : ToolVariant (.toolDelta i a) (.toolDelta i b)
  | ends (i a b) (status : defined (a.get "argumentsError") = defined (b.get "argumentsError")) :
      ToolVariant (.toolEnd i a) (.toolEnd i b)

private theorem tool_ends_related (s t : Cache) (i : String) (a b : Value)
    (status : defined (a.get "argumentsError") = defined (b.get "argumentsError")) :
    List.Forall₂ RelatedChunk (emitted s (.toolEnd i a)).toList (emitted t (.toolEnd i b)).toList := by
  cases h : defined (b.get "argumentsError") with
  | true => simp [emitted,status,h]
  | false =>
    simp only [emitted,status,h,Bool.false_eq_true,ite_false,Option.toList_some]
    exact .cons (.part i (.closes _ _ rfl rfl)) .nil

private theorem emitted_related (s t : Cache) {a b : Frame} (h : ToolVariant a b) :
    List.Forall₂ RelatedChunk (emitted s a).toList (emitted t b).toList := by
  cases h with
  | same =>
    cases a with
    | start => exact .nil
    | toolDelta i _ => exact .cons (.part i (.calls _ _ _ _ _ _)) .nil
    | toolEnd i c => exact tool_ends_related s t i c c rfl
    | _ => exact .cons (.part _ (.same _)) .nil
  | starts i _ _ => exact .cons (.part i (.same _)) .nil
  | deltas i _ _ => exact .cons (.part i (.calls _ _ _ _ _ _)) .nil
  | ends i a b h => exact tool_ends_related s t i a b h

theorem generated_chunks_related {xs ys : List Frame} (h : List.Forall₂ ToolVariant xs ys) (s t : Cache) :
    List.Forall₂ RelatedChunk (chunksBefore s xs) (chunksBefore t ys) := by
  induction h generalizing s t with
  | nil => exact .nil
  | cons h _ ih =>
    have join {a b c d : List Chunk} (one : List.Forall₂ RelatedChunk a b) (rest : List.Forall₂ RelatedChunk c d) :
        List.Forall₂ RelatedChunk (a ++ c) (b ++ d) := by
      induction one with
      | nil => exact rest
      | cons head _ tail => exact .cons head tail
    exact join (emitted_related s t h) (ih _ _)

theorem interrupted_tool_private {xs ys : List Frame} (h : List.Forall₂ ToolVariant xs ys) (n : Nat) :
    interrupted (consume ((chunksBefore {} xs).take n)) =
    interrupted (consume ((chunksBefore {} ys).take n)) := by
  apply interrupted_noninterference
  have keep {as bs : List Chunk} (r : List.Forall₂ RelatedChunk as bs) :
      List.Forall₂ RelatedChunk (as.take n) (bs.take n) := by
    induction r generalizing n with
    | nil => simp
    | cons head _ ih => cases n with
      | zero => exact .nil
      | succ n => exact .cons head (ih n)
  exact keep (generated_chunks_related h {} {})

theorem sdk_registration (hash : Hash) (lookup : Recorded) (api : String) (manual : Bool)
    (ctx : Value) (rows : List Row) (env : Env) (requested : Option String) (aborted : Bool)
    (fs : List Frame) (msg : Value) (tail : List Event) (exit : Exit)
    (ok : carries true (fs.findSome? issue).isSome msg = true)
    (jsString : Value → String) (parse : String → Value) (src : Value) (old : Recorded)
    (id : Nat) (fresh : old id = none) (d : String) :
    let req := bindPrefix hash lookup api manual ctx rows
    let cfg : Config := ⟨env,requested,req.digest,aborted⟩
    let s := consume (drive cfg eof {} (fs.map Event.frame ++ .done msg::tail)).chunks
    ((chunkJournal s exit).bind (fun (body,metaValue) => record old id (run jsString parse src body metaValue).digest id)) = some d ↔
      ∃ bs body, allBlocks s = some bs ∧
        committedBody exit (kind s) (duplicate (selected (kind s) bs)) (selected (kind s) bs) (interrupted s) = some body ∧
        ready jsString src body (replayAfter s bs) = true ∧ bs.length = (marks msg).length ∧
        Pure.dpbBound api = true ∧ digestOfSent hash ctx req.sent = d := by
  dsimp only
  rw [completed]
  have accepted : carries true (cached {} fs).bad.isSome msg = true := by simpa [first_error] using ok
  simp only [doneTrace,accepted,ite_true,prepend]
  simpa [raw,List.append_assoc] using sdk_finish_registration (chunksBefore {} fs ++ [usageOf msg])
    (finishReason env msg) exit hash lookup api manual ctx rows msg requested (cached {} fs).bad.isSome accepted
    jsString parse src old id fresh d

end HarnessSecurity.DshSdkEvents
