import «PiFileProgram.types»
import PiFilePlan
import Proofs

namespace HarnessSecurity.PiSessionAudit
open Pure

/-- The token identifies an input occurrence. The role of a custom entry is
carried here only as an observation, not a new field in the session file. -/
structure Row where
  tag : String
  role : String
  token : Nat
  deriving DecidableEq, Repr

structure Event where
  kind : String
  role : String
  token : Nat
  deriving DecidableEq, Repr

/-- Role after extension and public-listener dispatch. Only the session
handler's own message-entry writes are observed. -/
def entry (e : Event) : Option Row := do
  if !sessionEndEvent e.kind then none
  else if sessionCustomRole e.role then some ⟨"custom_message",e.role,e.token⟩
  else if sessionMessageRole e.role then some ⟨"message",e.role,e.token⟩ else none

inductive Request
  | mkdir | openNew | write (row : Row) | close | append (row : Row)
  | syncFile | syncDirectory
  deriving DecidableEq, Repr

structure State where
  memory : List Row := []
  flushed : Bool := false
  requests : List Request := []
  deriving DecidableEq, Repr

def issue (s : State) (r : Row) : PiFilePlan.Op → State
  | .flushed => {s with flushed := true}
  | .writeAll => {s with requests := s.requests ++ s.memory.map Request.write}
  | .mkdir => {s with requests := s.requests ++ [.mkdir]}
  | .openNew => {s with requests := s.requests ++ [.openNew]}
  | .close => {s with requests := s.requests ++ [.close]}
  | .append => {s with requests := s.requests ++ [.append r]}

def hasChat (rows : List Row) := rows.any fun r => sessionConversation r.tag r.role

def append (enabled pathPresent : Bool) (s : State) (r : Row) : State :=
  let next := {s with memory := s.memory ++ [r]}
  let ops := if sessionSkipFile enabled pathPresent then []
    else if !s.flushed then (if hasChat next.memory then PiFilePlan.first else [])
    else PiFilePlan.later
  ops.foldl (fun acc op => issue acc r op) next

def step (s : State) (e : Event) : State :=
  match entry e with
  | none => s
  | some r => append true true s r

def run (s : State) (events : List Event) := events.foldl step s

theorem entry_exact (e : Event) (r : Row) :
    entry e = some r ↔ e.kind = "message_end" ∧
      ((e.role = "custom" ∧ ⟨"custom_message",e.role,e.token⟩ = r) ∨
        ((e.role = "system" ∨ e.role = "user" ∨ e.role = "assistant" ∨ e.role = "toolResult") ∧
          ⟨"message",e.role,e.token⟩ = r)) := by
  by_cases endEvent : e.kind = "message_end"
  · by_cases custom : e.role = "custom"
    · simp [entry,sessionEndEvent,sessionCustomRole,endEvent,custom]
    · by_cases regular : e.role = "system" ∨ e.role = "user" ∨ e.role = "assistant" ∨ e.role = "toolResult" <;>
        simp [entry,sessionEndEvent,sessionCustomRole,sessionMessageRole,endEvent,custom,regular]
  · simp [entry,sessionEndEvent,endEvent]

theorem first_write_sequence (s : State) (r : Row) (fresh : s.flushed = false)
    (chat : hasChat (s.memory ++ [r]) = true) :
    append true true s r = ⟨s.memory ++ [r],true,
      s.requests ++ [.mkdir,.openNew] ++ (s.memory ++ [r]).map Request.write ++ [.close]⟩ := by
  simp [append,fresh,chat,sessionSkipFile,PiFilePlan.first,issue,List.foldl,List.append_assoc]

theorem subsequent_write (s : State) (r : Row) (existsFile : s.flushed = true) :
    append true true s r = ⟨s.memory ++ [r],true,s.requests ++ [.append r]⟩ := by
  simp [append,existsFile,sessionSkipFile,PiFilePlan.later,issue]

theorem deferred_write (s : State) (r : Row) (fresh : s.flushed = false)
    (noChat : hasChat (s.memory ++ [r]) = false) :
    append true true s r = {s with memory := s.memory ++ [r]} := by
  simp [append,fresh,noChat,sessionSkipFile]

/-- A Node write can succeed before the operating system makes it durable. -/
def written (xs : List Request) : List Row := xs.filterMap fun
  | .write r | .append r => some r
  | _ => none

def barriers (xs : List Request) := xs.filter fun op => op == .syncFile || op == .syncDirectory

private theorem append_preserves (s : State) (r : Row)
    (h : written s.requests = if s.flushed then s.memory else []) :
    let next := append true true s r
    (written next.requests = if next.flushed then next.memory else []) ∧ barriers next.requests = barriers s.requests := by
  cases f : s.flushed with
  | true => rw [subsequent_write _ _ f]; simp_all [written,barriers]
  | false =>
    cases c : hasChat (s.memory ++ [r]) with
    | true => rw [first_write_sequence _ _ f c]; simp_all [written,barriers,List.filterMap_map,List.filter_map]
    | false => rw [deferred_write _ _ f c]; simp_all

theorem write_history (s : State) (events : List Event)
    (h : written s.requests = if s.flushed then s.memory else []) :
    let final := run s events
    (written final.requests = if final.flushed then final.memory else []) ∧ barriers final.requests = barriers s.requests := by
  induction events generalizing s with
  | nil => exact ⟨h,rfl⟩
  | cons e es ih =>
    have next : (written (step s e).requests = if (step s e).flushed then (step s e).memory else []) ∧
        barriers (step s e).requests = barriers s.requests := by
      cases er : entry e with
      | none => simpa only [step,er] using And.intro h (Eq.refl (barriers s.requests))
      | some r => simpa only [step,er] using append_preserves s r h
    have rest := ih (step s e) next.1
    exact ⟨rest.1, rest.2.trans next.2⟩

private theorem append_memory (s : State) (r : Row) (consistent : s.flushed = hasChat s.memory) :
    let next := append true true s r
    next.memory = s.memory ++ [r] ∧ next.flushed = hasChat next.memory := by
  cases f : s.flushed with
  | true =>
    rw [subsequent_write _ _ f]
    have h : hasChat s.memory = true := consistent.symm.trans f
    simp [hasChat] at h ⊢
    obtain ⟨m, hm, ok⟩ := h
    exact Or.inl ⟨m,hm,ok⟩
  | false =>
    cases c : hasChat (s.memory ++ [r]) with
    | false => rw [deferred_write _ _ f c]; simp [f,c]
    | true => rw [first_write_sequence _ _ f c]; simp [c]

private theorem memory_history (s : State) (events : List Event) (consistent : s.flushed = hasChat s.memory) :
    let final := run s events
    final.memory = s.memory ++ events.filterMap entry ∧ final.flushed = hasChat final.memory := by
  induction events generalizing s with
  | nil => exact ⟨(List.append_nil _).symm,consistent⟩
  | cons e es ih =>
    cases er : entry e with
    | none =>
      simpa [run,step,er] using ih s consistent
    | some r =>
      have next := append_memory s r consistent
      have rest := ih (append true true s r) next.2
      simpa [run,step,er,next.1,List.append_assoc] using rest

/-- Starting with setup rows only, this gives the entire ordered sequence of
row writes requested by the default writer. OS durability is not an input. -/
theorem default_file_history (setup : List Row) (noChat : hasChat setup = false) (events : List Event) :
    let final := run {memory := setup} events
    let rows := setup ++ events.filterMap entry
    final.memory = rows ∧ written final.requests = (if hasChat rows then rows else []) ∧
      barriers final.requests = [] := by
  have mem := memory_history {memory := setup} events noChat.symm
  have io := write_history {memory := setup} events rfl
  exact ⟨mem.1,by rw [io.1,mem.2,mem.1],io.2⟩

theorem erase_non_messages (s : State) (events : List Event) :
    run s events = run s (events.filter fun e => sessionEndEvent e.kind) := by
  induction events generalizing s with
  | nil => rfl
  | cons e es ih =>
    cases k : sessionEndEvent e.kind with
    | false =>
      have ignored : step s e = s := by simp [step,entry,k]
      simp [run,k,ignored]
      exact ih s
    | true =>
      simp [run,k]
      exact ih (step s e)

/-- Membership of a selected call ID in Agent.state.pendingToolCalls while
the same agent run is active. An ID is independent of the message occurrence. -/
def pendingAfter (query : String) (initial : Bool) (trace : List (Event × String)) : Bool :=
  trace.foldl (fun before (e,id) => sessionPending e.kind (id == query) before) initial

theorem start_visible_only_in_runtime (s : State) (role id : String) (token : Nat) (prior : Bool)
    (tail : List Event) :
    let e : Event := ⟨"tool_execution_start",role,token⟩
    pendingAfter id prior [(e,id)] = true ∧ run s (e :: tail) = run s tail := by
  simp [pendingAfter,sessionPending]
  rfl

theorem end_clears_pending_without_appending (s : State) (role id : String) (token : Nat) (prior : Bool)
    (tail : List Event) :
    let e : Event := ⟨"tool_execution_end",role,token⟩
    pendingAfter id prior [(e,id)] = false ∧ run s (e :: tail) = run s tail := by
  simp [pendingAfter,sessionPending]
  rfl

/-- At entry to executeToolCalls, sampling stops before the batch emits any
tool event. The callback role is the ordinary unreplaced assistant role. -/
def atBatch (s : State) (token : Nat) (iterableEnded listenerReturned : Bool)
    (stop : String) (hasCalls : Bool) : Option State :=
  if listenerReturned && sessionBatch stop hasCalls then
    some (step s ⟨sessionFinalEvent iterableEnded,"assistant",token⟩)
  else none

theorem batch_entry_iff (s : State) (token : Nat) (ended ok : Bool) (stop : String) (calls : Bool) :
    (atBatch s token ended ok stop calls).isSome = true ↔
    ok = true ∧ calls = true ∧ stop ≠ "error" ∧ stop ≠ "aborted" ∧ stop ≠ "length" := by
  simp [atBatch,sessionBatch]
  grind

theorem assistant_written_before_batch (s file : State) (token : Nat) (ended ok : Bool) (stop : String)
    (calls : Bool) (entered : atBatch s token ended ok stop calls = some file)
    (consistent : written s.requests = if s.flushed then s.memory else []) :
    written file.requests = s.memory ++ [⟨"message","assistant",token⟩] ∧
    barriers file.requests = barriers s.requests := by
  unfold atBatch at entered
  split at entered
  · cases ended <;> simp [sessionFinalEvent,step,entry,sessionEndEvent,sessionMessageRole,
      sessionCustomRole] at entered
    all_goals
      subst file
      have sound := append_preserves s ⟨"message","assistant",token⟩ consistent
      cases f : s.flushed with
      | true => simpa [subsequent_write _ _ f] using sound
      | false =>
        have h : hasChat (s.memory ++ [⟨"message","assistant",token⟩]) = true := by
          simp [hasChat,sessionConversation]
        simpa [first_write_sequence _ _ f h] using sound
  · contradiction

open Lean

/-- Inputs to SessionManager.appendMessage. Parent IDs are null at the root. -/
structure MessageInput where
  id : String
  parent : Option String
  stamp : String
  message : Json

private def jsonField (j : Json) (key : String) := (j.getObjVal? key).toOption.getD .null
private def strField (j : Json) (key : String) := ((jsonField j key).getStr?).toOption.getD ""

def declaredCalls (m : Json) : List Json :=
  ((jsonField m "content").getArr?.toOption.getD #[]).toList.filter fun b => sessionCallBlock (strField b "type")

def messageRows (input : Nat → MessageInput) (rows : List Row) : List Json :=
  rows.filterMap fun r => if r.tag = "message" then
    let m := input r.token
    some (PiFilePlan.messageEntry m.id m.parent m.stamp m.message)
  else none

/-- Observe all regular JSONL message entries at the ordinary batch boundary.
Only successful JSON serialization of ordinary JSON-valued messages is modeled. -/
def batchMessageRows (s : State) (token : Nat) (ended ok : Bool) (input : Nat → MessageInput) : Option (List Json) := do
  let m := (input token).message
  if strField m "role" ≠ "assistant" then none else
    let file ← atBatch s token ended ok (strField m "stopReason") (!(declaredCalls m).isEmpty)
    pure (messageRows input (written file.requests))

theorem written_intent_exact (s : State) (token : Nat) (ended ok : Bool) (input : Nat → MessageInput)
    (observed : List Json) (atEntry : batchMessageRows s token ended ok input = some observed)
    (consistent : written s.requests = if s.flushed then s.memory else []) :
    let m := input token
    let record := PiFilePlan.messageEntry m.id m.parent m.stamp m.message
    observed = messageRows input s.memory ++ [record] ∧
    record.getObjVal? "message" = .ok m.message ∧
    declaredCalls (jsonField record "message") = declaredCalls m.message ∧
    (declaredCalls m.message).isEmpty = false := by
  dsimp only [batchMessageRows] at atEntry
  split at atEntry
  · contradiction
  · cases h : atBatch s token ended ok (strField (input token).message "stopReason")
        (!(declaredCalls (input token).message).isEmpty) with
    | none => simp [h] at atEntry
    | some file =>
      have permitted := (batch_entry_iff s token ended ok (strField (input token).message "stopReason")
        (!(declaredCalls (input token).message).isEmpty)).mp (by simp [h])
      have rows := (assistant_written_before_batch _ _ _ _ _ _ _ h consistent).1
      simp [h] at atEntry
      subst observed
      exact ⟨by simp [rows,messageRows],rfl,rfl,by simpa using permitted.2.1⟩

theorem batch_start_file_observation (s : State) (role : String) (token : Nat) :
    piSerialOrder = #["emitStart","dispatch"] ∧ piParallelOrder = piSerialOrder ∧
    step s ⟨"tool_execution_start",role,token⟩ = s :=
  ⟨pi_batch_start_order.1,pi_batch_start_order.2,rfl⟩

end HarnessSecurity.PiSessionAudit
