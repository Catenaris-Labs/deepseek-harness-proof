import Model
import Lean.Data.Json


/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Unit19

attribute [local simp] Model.putAt

def updateAt [DecidableEq κ] (items : κ → α) (key : κ) (value : α) : κ → α :=
  Model.putAt items key value

structure Payload where
  value : String
  failed : Model.ToolResultFailed
  deriving DecidableEq, FromJson, ToJson

structure BatchResult where
  id : Model.ToolCallId
  payload : Payload
  deriving DecidableEq, FromJson, ToJson

abbrev Ready := Model.ToolCallId → Option Payload

/-- Commit contiguous ready slots in model order (native) or submission order (PTC). -/
def commit (ready : Ready) : List Model.ToolCallId → List BatchResult
  | [] => []
  | id :: rest => match ready id with
    | none => []
    | some payload => ⟨id, payload⟩ :: commit ready rest

inductive JobPhase | running | completed | failed | killed
  deriving DecidableEq

structure BufferedJob extends Model.JobOutput JobPhase where
  status := .running
  cursor : Nat := 0
  deriving DecidableEq

abbrev Registry := Model.JobId → BufferedJob

def finishJob (jobs : Registry) (id : Model.JobId) (status : JobPhase) : Registry :=
  if (jobs id).status = .running then updateAt jobs id { jobs id with status }
  else jobs

def writeJob (jobs : Registry) (id : Model.JobId) (text : String) : Registry :=
  if (jobs id).status = .running then updateAt jobs id { jobs id with output := (jobs id).output ++ Model.jobChunk text }
  else jobs

def view (jobs : Registry) (id : Model.JobId) : List String × Registry := ((jobs id).output, jobs)

def consume (jobs : Registry) (id : Model.JobId) : List String × Registry :=
  let job := jobs id
  (job.output.drop job.cursor, updateAt jobs id { job with cursor := job.output.length })

inductive ToolBatchScenario | nativeReads | ptcReads | nativeJobs | ptcJobs
  deriving DecidableEq, FromJson

structure ParallelObservation where
  starts : List Model.ToolCallId
  physicalCompletion : List Model.ToolCallId
  beforeHead : List Model.ToolCallId
  commits : List BatchResult
  received : List BatchResult
  deriving FromJson

structure JobObservation where
  label : String
  startedId : Model.JobId
  registeredId : Model.JobId
  runningId : Model.JobId
  finalId : Model.JobId
  observedId : Model.JobId
  runningStatus : String
  terminalStatus : String
  modelStatus : String
  observedStatus : String
  terminalDetail : String
  modelDetail : String
  observedDetail : String
  runningOutput : List String
  finalOutput : List String
  repeatOutput : List String
  browserOutput : List String
  nestedOwner : Bool
  deriving FromJson

structure ToolBatchOutput where
  parallel : Option ParallelObservation
  jobs : Option (List JobObservation)
  deriving FromJson

def judgeParallel (out : ParallelObservation) : Option String := do
  let ids : List Model.ToolCallId := [⟨"a"⟩, ⟨"b"⟩, ⟨"c"⟩]
  let ready : Ready := fun id =>
    if id = ⟨"b"⟩ then some ⟨"MISSING_B", true⟩
    else some ⟨"READ_" ++ id.raw.toUpper, false⟩
  let expected := commit ready ids
  if out.starts != ids || out.physicalCompletion != ids.reverse || out.beforeHead != [] then
    return "body overlap, reverse completion, or the ordered commit barrier was not observed"
  if out.commits != expected || out.received != expected then
    return "the durable records or receiving caller associated a result with the wrong call"
  none

def statusText : JobPhase → String
  | .running => "running"
  | .completed => "completed"
  | .failed => "failed"
  | .killed => "killed"

def judgeJobs (nested : Bool) (out : List JobObservation) : Option String := do
  if out.map JobObservation.label != ["A", "B", "C", "F"] then
    return "job fixtures missing"
  if (out.map JobObservation.startedId).eraseDups.length != out.length then
    return "two jobs shared an identity"
  for job in out do
    let id := job.startedId
    if id.raw.isEmpty || job.registeredId != id || job.runningId != id || job.finalId != id || job.observedId != id
        || job.nestedOwner != nested then
      return "identity changed between the tool, owner log, model read, and Web output"
    let (terminal, detail, tail) :=
      if job.label = "A" then (JobPhase.completed, "exit code: 0", ["A_END"])
      else if job.label = "B" then (JobPhase.completed, "exit code: 7", ["B_END"])
      else if job.label = "C" then (JobPhase.killed, "cancelled by the user", [])
      else (JobPhase.failed, "UNIT19_PRODUCER_FAILED", ["F_END"])
    let running := writeJob (fun _ => {}) id (job.label ++ "_RUN")
    let (early, cursor) := consume (view running id).2 id
    let withTail := tail.foldl (fun registry line => writeJob registry id line) cursor
    let settled := finishJob withTail id terminal
    let (delta, finalCursor) := consume settled id
    let status := statusText (settled id).status
    if job.runningStatus != statusText (running id).status || job.terminalStatus != status
        || job.modelStatus != status || job.observedStatus != status || !job.terminalDetail.contains detail
        || !job.modelDetail.contains detail || !job.observedDetail.contains detail then
      return "the job's terminal status or detail was attributed to the wrong job"
    if job.runningOutput != early || job.finalOutput != delta || job.repeatOutput != (consume finalCursor id).1
        || job.browserOutput != (view settled id).1 then
      return "a cursor consumed another job's output, duplicated output, or advanced on a browser observation"
  none

def judge (scenario : ToolBatchScenario) (out : ToolBatchOutput) : Option String :=
  match scenario, out.parallel, out.jobs with
  | .nativeReads, some checks, none | .ptcReads, some checks, none => judgeParallel checks
  | .nativeJobs, none, some checks => judgeJobs false checks
  | .ptcJobs, none, some checks => judgeJobs true checks
  | _, _, _ => some "missing observations for this scenario"

/-- Each release makes its slot ready. A missing head blocks the entire suffix. -/
def predict (releases : List Model.ToolCallId) : List (List BatchResult) := Id.run do
  let mut ready : Ready := fun _ => none
  let mut rows := []
  for id in releases do
    let value := if id == ⟨"b"⟩ then "MISSING_B" else "READ_" ++ id.raw.toUpper
    ready := updateAt ready id (some ⟨value, id == ⟨"b"⟩⟩)
    rows := rows ++ [commit ready [⟨"a"⟩, ⟨"b"⟩, ⟨"c"⟩]]
  return rows

inductive JobAction | appendLine | read | view | finish | fail | kill
  deriving FromJson

structure JobOp where
  action : JobAction
  label : String
  text : String
  deriving FromJson

def jobSteps (ops : List JobOp) : List Json := go (fun _ => {}) ops
where
  go (jobs : Registry) : List JobOp → List Json
    | [] => []
    | e :: rest =>
      let id := e.label
      let (lines, after) := match e.action with
        | .read => consume jobs ⟨id⟩
        | .view => view jobs ⟨id⟩
        | .finish => ([],finishJob jobs ⟨id⟩ .completed)
        | .fail => ([],finishJob jobs ⟨id⟩ .failed)
        | .kill => ([],finishJob jobs ⟨id⟩ .killed)
        | .appendLine => ([],writeJob jobs ⟨id⟩ e.text)
      let state := fun key => (statusText (after key).status,(view after key).1)
      Json.mkObj [("reply",toJson lines),("a",toJson (state ⟨"A"⟩)),("b",toJson (state ⟨"B"⟩))] :: go after rest

/-- All four producers have published their first line before any of their
terminal barriers is opened. Model Web's non-consuming view for every job
after each release, including the producers which are still running. -/
def webJobs (labels : List String) : List Json := Id.run do
  let mut jobs : Registry := fun _ => {}
  for label in labels do jobs := writeJob jobs ⟨label⟩ (label ++ "_RUN")
  let row := fun (r : Registry) => toJson (labels.map fun (k : String) => (statusText (r ⟨k⟩).status,(view r ⟨k⟩).1))
  let mut rows := #[row jobs]
  for (label,status) in [("B",JobPhase.completed),("F",.failed),("A",.completed),("C",.killed)] do
    if status != .killed then jobs := writeJob jobs ⟨label⟩ (label ++ "_END")
    jobs := finishJob jobs ⟨label⟩ status
    rows := rows.push (row jobs)
  return rows.toList

inductive JobEvent | append (text : String) | settle (phase : JobPhase) | read

def jobStep (jobs : Registry) (input : Model.JobId × JobEvent) : Registry :=
  match input.2 with
  | .append v => writeJob jobs input.1 v
  | .settle p => finishJob jobs input.1 p
  | .read => (consume jobs input.1).2

def observedBuffer (k : Model.JobId) (jobs : Registry) : Option (Bool × List String) :=
  some (decide ((jobs k).status = .running),(jobs k).output)

end Unit19
