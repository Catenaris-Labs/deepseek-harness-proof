import Model
import Lean.Data.Json

open Lean

namespace Unit19

attribute [local simp] Model.putAt

def updateAt [DecidableEq κ] (items : κ → α) (key : κ) (value : α) : κ → α :=
  Model.putAt items key value

theorem update_preserves_other_identity (items : String → α) (key other : String) (value : α)
    (apart : other ≠ key) : updateAt items key value other = items other := by
  simp [updateAt, apart]

theorem distinct_completions_commute (items : String → α) (a b : String) (x y : α)
    (apart : a ≠ b) :
    updateAt (updateAt items a x) b y = updateAt (updateAt items b y) a x := by
  funext id
  by_cases first : id = a <;> by_cases second : id = b <;> simp_all [updateAt]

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

theorem unfinished_head_blocks_later_results (ready : Ready) (id : Model.ToolCallId) (rest : List Model.ToolCallId)
    (missing : ready id = none) : commit ready (id :: rest) = [] := by
  simp [commit, missing]

theorem each_result_uses_its_own_slot (ready : Ready) (ids : List Model.ToolCallId) (result : BatchResult)
    (present : result ∈ commit ready ids) : ready result.id = some result.payload := by
  induction ids with
  | nil => simp [commit] at present
  | cons id rest ih =>
    cases h : ready id with
    | none => simp [commit, h] at present
    | some value =>
      simp only [commit, h, List.mem_cons] at present
      rcases present with rfl | later
      · exact h
      · exact ih later

theorem committed_ids_are_a_prefix (ready : Ready) (ids : List Model.ToolCallId) :
    ∃ suffix, (commit ready ids).map BatchResult.id ++ suffix = ids := by
  induction ids with
  | nil => exact ⟨[], rfl⟩
  | cons id rest ih =>
    cases h : ready id with
    | none => exact ⟨id :: rest, by simp [commit, h]⟩
    | some value =>
      obtain ⟨suffix, eq⟩ := ih
      exact ⟨suffix, by simp [commit, h, eq]⟩

theorem all_completed_results_follow_submission_order (ready : Ready) (ids : List Model.ToolCallId)
    (done : ∀ id ∈ ids, (ready id).isSome = true) :
    (commit ready ids).map BatchResult.id = ids := by
  induction ids with
  | nil => rfl
  | cons id rest ih =>
    have head := done id (by simp)
    have tail := ih fun key mem => done key (by simp [mem])
    cases h : ready id <;> simp_all [commit]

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

theorem job_settlement_is_keyed (jobs : Registry) (id other : Model.JobId) (status : JobPhase)
    (apart : other ≠ id) : finishJob jobs id status other = jobs other := by
  unfold finishJob
  split <;> simp [updateAt, apart]

theorem terminal_job_cannot_change_status (jobs : Registry) (id : Model.JobId) (status : JobPhase)
    (terminal : (jobs id).status ≠ .running) : finishJob jobs id status = jobs := by
  simp [finishJob, terminal]

theorem terminal_job_cannot_append_output (jobs : Registry) (id : Model.JobId) (text : String)
    (terminal : (jobs id).status ≠ .running) : writeJob jobs id text = jobs := by
  simp [writeJob, terminal]

theorem output_is_keyed (jobs : Registry) (id other : Model.JobId) (text : String)
    (apart : other ≠ id) : writeJob jobs id text other = jobs other := by
  unfold writeJob
  split <;> simp [updateAt, apart]

theorem observing_does_not_advance_model_cursor (jobs : Registry) (id : Model.JobId) :
    consume (view jobs id).2 id = consume jobs id := by rfl

theorem consuming_one_job_preserves_other_jobs (jobs : Registry) (id other : Model.JobId)
    (apart : other ≠ id) : (consume jobs id).2 other = jobs other := by
  simp [consume, updateAt, apart]

theorem second_read_without_new_output_is_empty (jobs : Registry) (id : Model.JobId) :
    (consume (consume jobs id).2 id).1 = [] := by
  simp [consume, updateAt]

theorem later_read_returns_only_the_new_suffix (jobs : Registry) (id : Model.JobId) (text : String)
    (running : (jobs id).status = .running) :
    (consume (writeJob (consume jobs id).2 id text) id).1 = Model.jobChunk text := by
  simp [consume, writeJob, updateAt, running]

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

def jobFeedRefinement (k : Model.JobId) (jobs : Registry) : Smh.Refinement
    (⟨jobs,jobStep⟩ : Smh.Machine Registry _) (Model.followBuffer (observedBuffer k jobs)) where
  state := observedBuffer k
  event e := if e.1 = k then match e.2 with
    | .append x => some (.append x)
    | .settle .running | .read => none
    | .settle _ => some .finish
    else none
  init := rfl
  step s e := by
    obtain ⟨id,op⟩ := e
    by_cases same : id = k
    · subst id
      cases op with
      | append x | read => cases h : (s k).status <;>
          simp [jobStep, writeJob, consume, observedBuffer, updateAt, Model.followBuffer, h]
      | settle p => cases p <;> cases h : (s k).status <;>
          simp [jobStep, finishJob, observedBuffer, updateAt, Model.followBuffer, h]
    · cases op <;> simp [jobStep, writeJob, finishJob, consume, observedBuffer, same, updateAt, Ne.symm same]
      all_goals split <;> simp_all [Ne.symm same]

def sessionTrace (k : Model.CardOccurrence) (id : Model.JobId) (jobs : Registry) : Smh.Refinement Model.observedSession
    (Model.followBuffer (observedBuffer id jobs)) :=
  Model.observeUnit (jobFeedRefinement id jobs) (Model.onSurface k fun
    | .job j (.append x) => some (j,.append x)
    | .job j .finish => some (j,.settle .completed)
    | _ => none)

def sessionJobBuffer (k : Model.CardOccurrence) (job : Model.JobId) : Smh.Refinement
    (Model.sessionProtocol (Model.startSessionJob k job) (fun e : Model.FollowOp => match e with
      | .crash => .restart | op => .signal k (.job job op)))
    (Model.followBuffer (some (true,[]))) :=
  Model.jobBufferProjection k job

theorem sessionJobBufferMixed (k : Model.CardOccurrence) (job : Model.JobId) :
    (Model.surfaceSlice k).Tracks ((sessionJobBuffer k job).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

private def sessionJobBufferDecoder (k : Model.CardOccurrence) (job : Model.JobId) : Model.DecoderFor (sessionJobBuffer k job) where
  read
    | .restart => some .crash
    | .signal j (.job key x) => if j = k ∧ key = job then match x with | .append v => some (.append v) | .finish => some .finish | .crash => none else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; cases x <;> simp <;> grind

def sessionJobBufferExecution (k : Model.CardOccurrence) (job : Model.JobId) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution (Model.surfaceSlice k) (sessionJobBuffer k job) (sessionJobBufferDecoder k job)) :=
  Model.protocolExecutionProjection (Model.surfaceSlice k) (sessionJobBuffer k job) (sessionJobBufferMixed k job) (sessionJobBufferDecoder k job)

theorem jobFeedRefinementInHost (k : Model.JobId) (jobs : Registry) :
    Model.HostSubstitution (jobFeedRefinement k jobs) :=
  Model.substituteInHost _

theorem sessionJobBufferInHost (k : Model.CardOccurrence) (job : Model.JobId) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionJobBufferExecution k job)) :=
  Model.replayInHost _

end Unit19
