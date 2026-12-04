import FileMutation
import «FileReportProgram.types»

namespace HarnessSecurity.FileReport
open Pure Escalation FileWrite FileMutation

structure Run where
  preset : String
  request : EditRequest
  input : ToolInputs
  base : Policy
  decision : Decision
  history : List Event
  host : Host
  view : View

def Run.active (r : Run) := activate r.preset r.request r.input r.base r.decision r.history
def Run.execution (r : Run) := editCall r.preset r.request r.input r.base r.decision r.history r.host r.view

structure Applied where
  active : ActiveEdit
  actual : Target
  read : Read
  after : String

/-- afterPublish records whether the post-write probe and provider result construction
    returned. A normal probe that finds no entry has its own version rule below. -/
def applied (r : Run) : Option Applied := do
  let a ← r.active
  let actual ← ready r.host a.policy a.initial a.version r.view
  let input ← r.view.read actual.key
  let after ← edited r.request.request input.text
  guard (r.view.staged && r.view.atomicReturned && r.view.afterPublish)
  return ⟨a,actual,input,after⟩

theorem applied_iff (r : Run) (p : Applied) :
    applied r = some p ↔ r.active = some p.active ∧
      ready r.host p.active.policy p.active.initial p.active.version r.view = some p.actual ∧
      r.view.read p.actual.key = some p.read ∧ edited r.request.request p.read.text = some p.after ∧
      r.view.staged = true ∧ r.view.atomicReturned = true ∧ r.view.afterPublish = true := by
  rcases p with ⟨a,t,input,after⟩
  simp [applied,Option.bind_eq_some_iff,guard]

theorem provider_return_iff (r : Run) : r.execution.status = .returned ↔ (applied r).isSome = true := by
  change ((r.active).elim {} fun a => single r.host a.policy a.initial a.version r.view (.edit r.request.request)).status = _ ↔ _
  cases ha : r.active with
  | none => simp [applied,ha]
  | some a =>
    cases hr : ready r.host a.policy a.initial a.version r.view with
    | none => simp [applied,ha,hr,single]
    | some t =>
      cases hi : r.view.read t.key with
      | none => simp [applied,ha,hr,single,transform,hi]
      | some input =>
        cases he : edited r.request.request input.text with
        | none => simp [applied,ha,hr,single,transform,hi,he]
        | some after =>
          cases staged : r.view.staged <;> cases done : r.view.atomicReturned <;>
            cases post : r.view.afterPublish <;> simp [applied,ha,hr,single,transform,hi,he,staged,done,post]

structure Note where
  target : Target
  agent : Option Nat
  callId : String
  version : String
  deriving Repr, DecidableEq

structure Value where
  path : String
  before : String
  after : String
  deriving Repr, DecidableEq

structure Output where
  notice : Option Note := none
  value : Option Value := none
  deriving Repr, DecidableEq

def version (stat : Option String) (key : String) := frVersion stat.isSome (stat.getD "") key

def notice (r : Run) (p : Applied) (stat : String → Option String) : Note :=
  ⟨p.active.initial,r.request.agent,r.request.id,version (stat p.actual.key) p.actual.key⟩

def value (p : Applied) : Value := ⟨p.active.initial.key,p.read.text,p.after⟩

/-- notice observes invocation of ctx.emit. delivered records its normal return.
    No claim about a subscriber or persistent journal is built into this observation. -/
def report (r : Run) (stat : String → Option String) (delivered : Bool) : Output :=
  match applied r with
  | none => {}
  | some p => ⟨some (notice r p stat),if delivered then some (value p) else none⟩

def message (r : Run) (v : Value) := frMessage v.path r.request.request.allMatches

theorem returned_value_iff (r : Run) (stat : String → Option String) (delivered : Bool) (v : Value) :
    (report r stat delivered).value = some v ↔ delivered = true ∧
      ∃ p, applied r = some p ∧ v = value p := by
  cases h : applied r <;> cases delivered <;> simp [report,h,eq_comm]

theorem notice_iff (r : Run) (stat : String → Option String) (delivered : Bool) (n : Note) :
    (report r stat delivered).notice = some n ↔ ∃ p, applied r = some p ∧ n = notice r p stat := by
  cases h : applied r <;> simp [report,h,eq_comm]

theorem notice_version (r : Run) (p : Applied) (stat : String → Option String) :
    (notice r p stat).version = (stat p.actual.key).getD ("missing:" ++ p.actual.key) := by
  cases h : stat p.actual.key <;> simp [notice,version,frVersion,h]

theorem change_readback_version (r : Run) (left right : String → Option String) (delivered : Bool) :
    (report r left delivered).value = (report r right delivered).value := by
  cases h : applied r <;> simp [report,h]

private theorem operations_exist (v : View) :
    ∃ op, op ∈ operations .unconditional v.platform v.sourceHasMode v.missingOnReplace := by
  cases win : fwReplace v.platform v.sourceHasMode <;> cases miss : v.missingOnReplace <;> simp_all [operations]

/-- A returned object has an unbroken witness from its agent and first resolution
    to the prepared edit, published bytes and observed version. The reported key
    is the first key; the path passed to publication is the provider's checked key. -/
theorem edit_report_evidence (r : Run) (stat : String → Option String) (delivered : Bool)
    (v : Value) (ok : (report r stat delivered).value = some v) :
    ∃ p, applied r = some p ∧ r.active = some p.active ∧
      r.input.initial r.request.agent r.request.path = some p.active.initial ∧
      checked r.host p.active.policy p.active.initial = some p.actual ∧
      (report r stat delivered).notice = some (notice r p stat) ∧
      v.path = p.active.initial.key ∧ v.before = p.read.text ∧ v.after = p.after ∧
      (∃ op, Effect.put op p.actual.key (restore p.read.crlf v.after) ∈ r.execution.effects) ∧
      (v.path = p.actual.key ↔ p.active.initial.key = p.actual.key) := by
  obtain ⟨hd,p,hp,rfl⟩ := (returned_value_iff ..).1 ok
  obtain ⟨ha,hr,hi,he,hs,hdone,hpost⟩ := (applied_iff ..).1 hp
  obtain ⟨checkedTarget,_⟩ := (ready_iff ..).1 hr
  refine ⟨p,hp,ha,((activation_iff ..).1 ha).2.2.1,checkedTarget,by simp [report,hp],
    rfl,rfl,rfl,?_,Iff.rfl⟩
  obtain ⟨op,mem⟩ := operations_exist r.view
  refine ⟨op,?_⟩
  change Effect.put op p.actual.key (restore p.read.crlf p.after) ∈
    ((r.active).elim {} fun a => single r.host a.policy a.initial a.version r.view (.edit r.request.request)).effects
  simpa [ha,single,hr,transform,hi,he,hs,putEffects] using
    (List.mem_map_of_mem (f := fun x => Effect.put x p.actual.key (restore p.read.crlf p.after)) mem)

theorem confirmation_fields (r : Run) (p : Applied) :
    message r (value p) = if r.request.request.allMatches then
      "The file " ++ p.active.initial.key ++ " has been updated. All occurrences were successfully replaced."
    else "The file " ++ p.active.initial.key ++ " has been updated successfully." := by rfl

/-- Node supplies five bigint fields. Their decimal spellings are concatenated
    in the order from the pinned versionOf template, independent of the file type. -/
structure Metadata where
  dev : Int
  ino : Int
  size : Int
  mtimeNs : Int
  ctimeNs : Int
  deriving Repr, DecidableEq

inductive StatResult
  | found (data : Metadata)
  | rejected (isError hasCode : Bool) (code : String)
  deriving Repr, DecidableEq

def token (m : Metadata) := frToken (toString m.dev) (toString m.ino) (toString m.size)
  (toString m.mtimeNs) (toString m.ctimeNs)

def probe : StatResult → Option (Option String)
  | .found m => some (some (token m))
  | .rejected err field code => if frAbsent err field code then some none else none

theorem absent_iff (s : StatResult) :
    probe s = some none ↔ s = .rejected true true "ENOENT" ∨ s = .rejected true true "ENOTDIR" := by
  cases s with
  | found m => simp [probe]
  | rejected err field code =>
    cases err <;> cases field <;> simp [probe,frAbsent]
    grind

theorem token_from_stat (s : StatResult) (v : String) :
    probe s = some (some v) ↔ ∃ m, s = .found m ∧ v = token m := by
  cases s with
  | found m => simp [probe,eq_comm]
  | rejected e h c => cases a : frAbsent e h c <;> simp [probe,a]

/-- Replace the coarse afterPublish flag with the actual stat classification.
    The earlier guard and atomic writer must already have returned. -/
def beforeReadback (r : Run) : Run := {r with view := {r.view with afterPublish := true}}

def nativeReport (r : Run) (readback : String → StatResult) (emitReturns : Bool) : Output := Id.run do
  let some p := applied (beforeReadback r) | return {}
  let some v := probe (readback p.actual.key) | return {}
  return ⟨some (notice r p (fun _ => v)),if emitReturns then some (value p) else none⟩

theorem native_notice_iff (r : Run) (readback : String → StatResult) (normal : Bool) (n : Note) :
    (nativeReport r readback normal).notice = some n ↔ ∃ p observed,
      applied (beforeReadback r) = some p ∧ probe (readback p.actual.key) = some observed ∧
      n = notice r p (fun _ => observed) := by
  cases hp : applied (beforeReadback r) with
  | none => simp [nativeReport,hp]
  | some p =>
    cases hv : probe (readback p.actual.key) <;> simp [nativeReport,hp,hv]
    grind

theorem native_confirmation_iff (r : Run) (readback : String → StatResult) (normal : Bool) (v : Value) :
    (nativeReport r readback normal).value = some v ↔ normal = true ∧ ∃ p,
      applied (beforeReadback r) = some p ∧ (probe (readback p.actual.key)).isSome = true ∧ v = value p := by
  cases hp : applied (beforeReadback r) with
  | none => simp [nativeReport,hp]
  | some p =>
    cases hv : probe (readback p.actual.key) <;> cases normal <;> simp [nativeReport,hp,hv]
    grind

end HarnessSecurity.FileReport
