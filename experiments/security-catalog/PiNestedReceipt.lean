import PiNestedAudit

namespace HarnessSecurity.PiNestedReceipt
open PiNestedAudit Lean

structure Scope where
  recorder : Nat
  nextId : Nat
  deriving BEq, DecidableEq, Repr

structure Runner where
  fresh : Nat := 0
  scopes : String → Option Scope := fun _ => none
  events : Nat → List Event := fun _ => []

structure Handle where
  parent : String
  id : String
  recorder : Nat
  index : Nat
  deriving BEq, DecidableEq, Repr

private def bindScope (s : Runner) (key : String) (v : Option Scope) : Runner :=
  {s with scopes := fun other => if other = key then v else s.scopes other}

private def addEvent (s : Runner) (key : Nat) (e : Event) : Runner :=
  {s with events := fun other => if other = key then e :: s.events key else s.events other}

/-- Project the operations before awaiting the start notification. An arena
index denotes a JS recorder identity, independent of external string IDs. -/
def beginCall (s : Runner) (parent name wire : String) : Runner × Handle :=
  let old := s.scopes parent
  let scope := old.getD ⟨s.fresh,1⟩
  let id := parent ++ "/" ++ toString scope.nextId
  let h : Handle := ⟨parent,id,scope.recorder,(starts (s.events scope.recorder)).length⟩
  let allocated := if old.isNone then {s with fresh := s.fresh + 1} else s
  let bumped := bindScope allocated parent (some {scope with nextId := scope.nextId + 1})
  (addEvent bumped scope.recorder (.start ⟨id,name,wire⟩),h)

/-- Child binding starts after queue admission. Finally removes the child
binding even when the host run rejects. A returned outcome then updates the
captured record object; a thrown host call skips the finish. -/
def enter (s : Runner) (h : Handle) := bindScope s h.id (some ⟨h.recorder,1⟩)
def leave (s : Runner) (h : Handle) := bindScope s h.id none
def finish (s : Runner) (h : Handle) (e : End) := addEvent s h.recorder (.finish h.index e)

def takeRecord (s : Runner) (key : String) : Runner × Option Summary :=
  (bindScope s key none, (s.scopes key).bind fun scope => snapshot (history (s.events scope.recorder)))

def clear (s : Runner) := {s with scopes := fun _ => none}

/-- The logical start occurrence exists even when the bounded recorder drops
    its row. The handle identifies the corresponding recorder and occurrence. -/
theorem issued_start (s : Runner) (parent name wire : String) :
    let (next,h) := beginCall s parent name wire
    h.parent = parent ∧ h.id = parent ++ "/" ++ toString ((s.scopes parent).getD ⟨s.fresh,1⟩).nextId ∧
    next.events h.recorder = .start ⟨h.id,name,wire⟩ :: s.events h.recorder := by
  cases old : s.scopes parent <;> simp [beginCall,addEvent,bindScope,old]

theorem nested_inherits_recorder (s : Runner) (parent : Handle) (name wire : String) :
    let child := (beginCall (enter s parent) parent.id name wire).2
    child.recorder = parent.recorder ∧ child.parent = parent.id ∧ child.id = parent.id ++ "/1" ∧
      child.index = (starts (s.events parent.recorder)).length := by
  simp [beginCall,enter,bindScope]
  rw [String.append_assoc]
  congr 1

theorem capture_survives_rebinding (s : Runner) (h : Handle) (e : End) (k : Nat) :
    (finish s h e).events k = if k = h.recorder then .finish h.index e :: s.events h.recorder else s.events k := rfl

theorem foreign_finish_preserves_summary (s : Runner) (h : Handle) (e : End) (key : String)
    (scope : Scope) (live : s.scopes key = some scope) (separate : scope.recorder ≠ h.recorder) :
    (takeRecord (finish s h e) key).2 = (takeRecord s key).2 := by
  simp [takeRecord,finish,addEvent,live,separate]

theorem take_once (s : Runner) (key other : String) (different : other ≠ key) :
    (takeRecord (takeRecord s key).1 key).2 = none ∧
    (takeRecord (takeRecord s key).1 other).2 = (takeRecord s other).2 := by
  simp [takeRecord,bindScope,different]

theorem cleared (s : Runner) (key : String) : (takeRecord (clear s) key).2 = none := rfl

def event (s : Runner) (kind role key : String) : Runner × Option Summary :=
  if Pure.nestedTake kind role then takeRecord s key
  else if kind = "agent_end" then (clear s,none) else (s,none)

theorem summary_origin (s : Runner) (kind role key : String) (v : Summary)
    (seen : (event s kind role key).2 = some v) :
    kind = "message_start" ∧ role = "toolResult" ∧ ∃ scope, s.scopes key = some scope ∧
      snapshot (history (s.events scope.recorder)) = some v ∧
      (v.complete = true ↔ Fits (starts (s.events scope.recorder)) ∧
        ∀ i < (starts (s.events scope.recorder)).length, (latest i (s.events scope.recorder)).isSome = true) := by
  unfold event at seen
  split at seen
  · rename_i yes
    obtain ⟨k,r⟩ : kind = "message_start" ∧ role = "toolResult" := by simpa [Pure.nestedTake] using yes
    cases selected : s.scopes key with
    | none => simp [takeRecord,selected] at seen
    | some scope =>
      simp [takeRecord,selected] at seen
      exact ⟨k,r,scope,rfl,seen,complete_means_finished _ _ seen⟩
  · split at seen <;> contradiction

/-- The error codec interprets the possibly sliced UTF-16 value. Parsing the
saved wire denotes the recorder's JSON.parse copy on JSON-compatible inputs. -/
def rowJson (errorString : List Nat → Json) (r : Row) : Json :=
  Json.mkObj ([("id",toJson r.label.id),("name",toJson r.label.name),("status",toJson r.label.status)] ++
    (match r.args with
      | .saved wire => [("arguments",(Json.parse wire).toOption.getD .null)]
      | .omitted n => [("argumentsBytes",toJson n)]) ++
    r.duration.toList.map (fun n => ("durationMs",toJson n)) ++
    r.errorUnits.toList.map (fun u => ("error",errorString u)))

def encoded (errorString : List Nat → Json) (v : Summary) :=
  Json.mkObj [("calls",toJson (v.rows.map (rowJson errorString))),("complete",toJson v.complete)]

def enrich (errorString : List Nat → Json) (message : Json) : Option Summary → Json
  | none => message
  | some v => message.setObjVal! "nestedCalls" (encoded errorString v)

/-- Ordinary result message with its other fields already fixed (including
separately combined usage). The same object reaches message_end and the
regular SessionManager writer with an already flushed session file. -/
theorem file_receipt (s : Runner) (key : String) (v : Summary) (errorString : List Nat → Json)
    (seen : (event s "message_start" "toolResult" key).2 = some v)
    (disk : PiSessionAudit.State) (flushed : disk.flushed = true) (token : Nat)
    (message : Json) (inputs : Nat → PiSessionAudit.MessageInput)
    (payload : (inputs token).message = enrich errorString message (event s "message_start" "toolResult" key).2) :
    ∃ scope, s.scopes key = some scope ∧
      (v.complete = true ↔ Fits (starts (s.events scope.recorder)) ∧
        ∀ i < (starts (s.events scope.recorder)).length, (latest i (s.events scope.recorder)).isSome = true) ∧
      PiSessionAudit.messageRows inputs (PiSessionAudit.written
        (PiSessionAudit.step disk ⟨"message_end","toolResult",token⟩).requests) =
      PiSessionAudit.messageRows inputs (PiSessionAudit.written disk.requests) ++
        [PiFilePlan.messageEntry (inputs token).id (inputs token).parent (inputs token).stamp
          (message.setObjVal! "nestedCalls" (encoded errorString v))] := by
  obtain ⟨_,_,scope,selected,_,iff⟩ := summary_origin s _ _ _ _ seen
  refine ⟨scope,selected,iff,?_⟩
  have appended : PiSessionAudit.step disk ⟨"message_end","toolResult",token⟩ =
      PiSessionAudit.append true true disk ⟨"message","toolResult",token⟩ := rfl
  rw [appended,PiSessionAudit.subsequent_write _ _ flushed]
  simp [PiSessionAudit.written,PiSessionAudit.messageRows,payload,seen,enrich]

end HarnessSecurity.PiNestedReceipt
