import PiErrorDisplay
import «PiStreamFailureProgram.types»

namespace HarnessSecurity.PiStreamFailure
open PiErrorDisplay Pure

structure OpenCall where
  name : String
  id : String

/-- Each recognized item that creates a block gets the position of its event
    in the input as its occurrence. The SDK's output index can be reused. -/
inductive Item
  | text | reasoning | json (call : OpenCall) | custom (call : OpenCall) | ignored

def Item.tag : Item → Nat
  | .text => 1 | .reasoning => 2 | .json _ => 3 | .custom _ => 4 | .ignored => 0

def Item.tool : Item → Option OpenCall
  | .json c | .custom c => some c
  | _ => none

inductive ItemEvent
  | added (index : Nat) (item : Item)
  | done (index : Nat) (item : Item)

inductive Change
  | opened (token : Nat) (call : OpenCall)
  | closed (token : Nat)

abbrev Slots := Nat → Option (Nat × Nat)

def create (slots : Slots) (pos index : Nat) (item : Item) : Slots × List Change :=
  if item.tag = 0 then (slots,[]) else
    (fun k => if k = index then some (item.tag,pos) else slots k,
      (item.tool.map (Change.opened pos)).toList)

def changes (slots : Slots) (pos : Nat) : ItemEvent → Slots × List Change
  | .added i item => create slots pos i item
  | .done i item =>
    let (next,opened) := if (slots i).isSome then (slots,[]) else create slots pos i item
    match next i with
    | some (tag,token) =>
      if tag = item.tag then
        (fun k => if k = i then none else next k,
         opened ++ (item.tool.map (fun _ => Change.closed token)).toList)
      else (next,opened)
    | none => (next,opened)

def trace (slots : Slots) (pos : Nat) : List ItemEvent → List Change
  | [] => []
  | e::es =>
    let (next,ops) := changes slots pos e
    ops ++ trace next (pos+1) es

abbrev Pending := List (Nat × OpenCall)

def applyChanges (initial : Pending) : List Change → Pending
  | [] => initial
  | .opened id c :: es => applyChanges (initial ++ [(id,c)]) es
  | .closed id :: es => applyChanges (initial.filter (fun p => p.1 != id)) es

def stays (id : Nat) : List Change → Bool
  | [] => true
  | .opened _ _ :: es => stays id es
  | .closed k :: es => id != k && stays id es

/-- Inspect each opening in arrival order and retain exactly those with no
    later close of that same block occurrence. -/
def unmatched : List Change → Pending
  | [] => []
  | .opened id c :: es => (if stays id es then [(id,c)] else []) ++ unmatched es
  | .closed _ :: es => unmatched es

theorem exact_pending (ops : List Change) (initial : Pending) :
    applyChanges initial ops = initial.filter (fun p => stays p.1 ops) ++ unmatched ops := by
  induction ops generalizing initial with
  | nil => simp [applyChanges,stays,unmatched]
  | cons op ops ih =>
    cases op with
    | opened id c =>
      cases h : stays id ops <;> simp [applyChanges,ih,stays,unmatched,h,List.append_assoc]
    | closed k =>
      simp [applyChanges,ih,stays,unmatched,List.filter_filter,Bool.and_comm]

def pendingCalls (events : List ItemEvent) :=
  (applyChanges [] (trace (fun _ => none) 0 events)).map Prod.snd

theorem pending_in_order (events : List ItemEvent) :
    pendingCalls events = (unmatched (trace (fun _ => none) 0 events)).map Prod.snd := by
  simp [pendingCalls,exact_pending]

inductive Failure
  | provider (hasError : Bool) (code message incompleteReason : String)
  | event (code message : String)
  | ordinary (message : String)

def failureText : Failure → String
  | .provider present code msg why => piStreamFailed present code msg why
  | .event code msg => piStreamEventError code msg
  | .ordinary msg => msg

/-- Conditions observed after normal iteration of the SDK stream. The list
    follows JavaScript Set insertion order and refers to block occurrences. -/
def afterStream (saw : Bool) (stop previous : String) (unfinished : List OpenCall)
    (aborted : Bool) : Option Failure :=
  match piStreamExit saw stop (!unfinished.isEmpty) aborted with
  | "eof" => some (.ordinary piStreamEof)
  | "unfinished" => unfinished.head?.map (fun c => .ordinary (piStreamUnfinished c.name c.id))
  | "aborted" => some (.ordinary piStreamAbort)
  | "pending" => some (.ordinary piStreamPending)
  | "failed" => some (.ordinary (if previous.isEmpty then piStreamUnknown else previous))
  | _ => none

structure Final (α : Type) where
  content : List α
  result : Display

/-- Plain Error from stream processing, with no SDK status, body or nested
    cause. The adapter mutates the stop reason and error message in place. -/
def caught (content : List α) (signal : Bool) (f : Failure) : Final α :=
  ⟨content,⟨piErrReason signal,hinted (units (failureText f))⟩⟩

theorem early_eof (stop previous : String) (calls : List OpenCall) (aborted : Bool) :
    afterStream false stop previous calls aborted = some (.ordinary piStreamEof) := by
  simp [afterStream,piStreamExit]

theorem unfinished_first (c : OpenCall) (rest : List OpenCall) (previous : String) (aborted : Bool) :
    afterStream true "toolUse" previous (c::rest) aborted =
      some (.ordinary (piStreamUnfinished c.name c.id)) := by
  simp [afterStream,piStreamExit]

theorem regular_finish_iff (saw : Bool) (stop previous : String) (calls : List OpenCall) (aborted : Bool) :
    (afterStream saw stop previous calls aborted).isNone = true ↔
      saw = true ∧ (stop ≠ "toolUse" ∨ calls = []) ∧ aborted = false ∧
        stop ≠ "pending" ∧ stop ≠ "aborted" ∧ stop ≠ "error" := by
  cases saw <;> cases calls <;> cases aborted <;>
    simp [afterStream,piStreamExit] <;> split_ifs <;> simp_all <;> grind

theorem first_unclosed_at_finish (events : List ItemEvent) (id : Nat) (c : OpenCall)
    (rest : Pending) (first : unmatched (trace (fun _ => none) 0 events) = (id,c)::rest)
    (previous : String) (aborted : Bool) :
    afterStream true "toolUse" previous (pendingCalls events) aborted =
      some (.ordinary (piStreamUnfinished c.name c.id)) := by
  rw [pending_in_order,first]
  exact unfinished_first ..

theorem content_retained (blocks : List α) (signal : Bool) (f : Failure) :
    (caught blocks signal f).content = blocks := rfl

theorem batch_stopped (blocks : List α) (f : Failure) (s : PiSessionAudit.State)
    (token : Nat) (signal ended returned hasCalls : Bool) :
    PiSessionAudit.atBatch s token ended returned (caught blocks signal f).result.reason hasCalls = none := by
  cases signal <;> simp [caught,PiSessionAudit.atBatch,piErrReason,sessionBatch]

/-- At normal end of iteration the stream adapter still checks whether it
    can hand its message to the agent loop. An error raised by those checks
    goes through the same catch as an error raised during iteration. -/
def finalGate (s : PiSessionAudit.State) (token : Nat) (returned saw : Bool) (stop previous : String)
    (events : List ItemEvent) (aborted hasCalls : Bool) :=
  let reason := match afterStream saw stop previous (pendingCalls events) aborted with
    | some _ => piErrReason aborted
    | none => stop
  PiSessionAudit.atBatch s token true returned reason hasCalls

theorem tool_use_batch_exact (s : PiSessionAudit.State) (token : Nat) (events : List ItemEvent)
    (returned saw aborted hasCalls : Bool) (previous : String) :
    (finalGate s token returned saw "toolUse" previous events aborted hasCalls).isSome = true ↔
      saw = true ∧ aborted = false ∧ returned = true ∧ hasCalls = true ∧
        unmatched (trace (fun _ => none) 0 events) = [] := by
  rw [finalGate,pending_in_order]
  cases h : unmatched (trace (fun _ => none) 0 events) <;>
    cases saw <;> cases aborted <;>
    simp [afterStream,piStreamExit,piErrReason,PiSessionAudit.atBatch,sessionBatch]
  simp +decide

/-- Normal, unchanged delivery to an enabled session file. The last write
    references this message, and no batch is admitted for this turn. -/
theorem journal_without_execution (s : PiSessionAudit.State) (token : Nat) (blocks : List α)
    (signal : Bool) (f : Failure) (payload : Nat → Option (Final α))
    (forwarded : payload token = some (caught blocks signal f)) (hasCalls : Bool) :
    ((deliveredRows s token).getLast?.bind (fun r => payload r.token)).map Final.content = some blocks ∧
    PiSessionAudit.atBatch s token true true (caught blocks signal f).result.reason hasCalls = none := by
  constructor
  · rw [journal_rows]
    cases s.flushed <;> simp [forwarded,caught]
  · exact batch_stopped ..

end HarnessSecurity.PiStreamFailure
