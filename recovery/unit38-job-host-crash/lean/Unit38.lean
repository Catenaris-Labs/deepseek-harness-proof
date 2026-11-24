import Model
import Lean.Data.Json
open Lean
namespace Unit38

attribute [local simp] Model.acceptedValue

structure History where
  id : Model.JobId
  owner : Model.SessionId
  settlement : Option String
  saved : List String
  noticeOutput : List String
  deriving DecidableEq, FromJson

structure JobRecoveryState where
  history : History
  live : Bool
  ring : List String
  runs : Nat
  deriving DecidableEq

/-- The local backend loses its registry and ring. Recovery serves the committed journal. -/
def restart (s : JobRecoveryState) : JobRecoveryState := { s with live := false, ring := [] }

/-- A follow operation requires a live record even when history contains its ID. -/
def retained (id : Model.JobId) (s : JobRecoveryState) : Option (List String) :=
  Model.acceptedValue (s.live && s.history.id == id) s.ring

theorem cold_follow_has_no_ring (id : Model.JobId) (s : JobRecoveryState) :
    retained id (restart s) = none := by simp [retained, restart]
theorem histories_survive_different_live_tails (a b : JobRecoveryState)
    (journal : a.history = b.history) (effects : a.runs = b.runs) :
    restart a = restart b := by
  cases a; cases b; simp_all [restart]

theorem keeps_registration_and_evidence (s : JobRecoveryState) : (restart s).history = s.history := rfl
theorem missing_settlement_stays_incomplete (s : JobRecoveryState) (h : s.history.settlement = none) :
    (restart s).history.settlement = none := h
theorem terminal_survives (s : JobRecoveryState) (v : String) (h : s.history.settlement = some v) :
    (restart s).history.settlement = some v := h
theorem registry_and_ring_lost (s : JobRecoveryState) : (restart s).live = false ∧ (restart s).ring = [] := ⟨rfl,rfl⟩
theorem no_replay (s : JobRecoveryState) : (restart s).runs = s.runs := rfl
theorem restart_twice (s : JobRecoveryState) : restart (restart s) = restart s := rfl

/-- The fixture uses only stdout, never evicts output before the consuming
    read and does not set a per-job output cap. Saved chunks therefore give
    the model cursor; follow reads leave that cursor unchanged. -/
def unread (s : JobRecoveryState) := s.ring.drop s.history.saved.length

def inlineOutput (limit : Nat) (header : String) (ring remaining : List String) : List String :=
  let body := String.join remaining
  let notice := header ++ (if body.isEmpty then ". No new output." else ". Output:\n" ++ (body.dropSuffix "\n").toString)
  if 0 < limit ∧ (String.join ring).utf8ByteSize ≤ limit ∧ notice.utf8ByteSize ≤ limit then remaining else []

inductive JobRecoveryEvent | append (chunk : String) | saveRead (count : Nat)
  | finish (status header : String) (budget : Nat) | crash

def step (s : JobRecoveryState) : JobRecoveryEvent → JobRecoveryState
  | .crash => restart s
  | .append x => if s.live && s.history.settlement.isNone then {s with ring := s.ring ++ Model.jobChunk x} else s
  | .saveRead count =>
    if s.live then {s with history.saved := s.history.saved ++ (unread s).take count} else s
  | .finish status header limit =>
    if s.live && s.history.settlement.isNone then
      {s with history.settlement := some status, history.noticeOutput := inlineOutput limit header s.ring (unread s)}
    else s

theorem consumed_prefix_not_reread (s : JobRecoveryState) (savedPrefix tail : List String)
    (live : s.live = true) (ring : s.ring = savedPrefix ++ tail) (saved : s.history.saved = savedPrefix) :
    (step s (.saveRead tail.length)).history.saved = savedPrefix ++ tail ∧
    unread (step s (.saveRead tail.length)) = [] := by
  simp [step, unread, live, saved, ring, List.drop_append]

theorem oversized_stream_stays_out_of_notice (limit : Nat) (head : String) (ring tail : List String)
    (large : limit < (String.join ring).utf8ByteSize) : inlineOutput limit head ring tail = [] := by
  simp [inlineOutput, Nat.not_le.mpr large]

theorem cold_job_ignores_stale_producer (s : JobRecoveryState) (events : List JobRecoveryEvent) :
    events.foldl step (restart s) = restart s := by
  induction events with
  | nil => rfl
  | cons e es ih => cases e <;> simpa [step,restart] using ih

def beforeCrash (id : Model.JobId) (owner : Model.SessionId) (terminal : Option String) (wide : Bool) : JobRecoveryState :=
  let tail := "U38_TAIL" ++ String.ofList (List.replicate (if wide then 4096 else 0) '.') ++ "\n"
  let events := [.append "U38_SAVED\n", .saveRead 1, .append tail] ++
    terminal.toList.map fun status =>
      let detail := if status == "killed" then "cancelled by the user" else "probe finished"
      let header := "background job " ++ id.raw ++ " (bash: Unit 38 probe) finished [status: " ++ status ++ ", " ++ detail ++ "]"
      JobRecoveryEvent.finish status header 2048
  events.foldl step ⟨⟨id,owner,none,[],[]⟩,true,[],1⟩

private def markers (chunks : List String) := chunks.filterMap fun chunk =>
  if chunk.startsWith "U38_SAVED" then some "read" else if chunk.startsWith "U38_TAIL" then some "ring" else none

private def observedHistory (h : History) : History :=
  {h with saved := markers h.saved, noticeOutput := markers h.noticeOutput}

structure Cold where
  history : History
  listed : Bool
  followMissing : Bool
  killMissing : Bool
  deriving FromJson
structure JobRecoveryTrace where
  id : Model.JobId
  owner : Model.SessionId
  disk : History
  afterStop : String
  liveStatus : String
  liveOutput : List String
  cold : List Cold
  originalRuns : Nat
  laterRuns : Nat
  deriving FromJson

def judge (mode : String) (o : JobRecoveryTrace) : Option String := Id.run do
  if !["running","completed","killed","completed-large"].contains mode then return some "unknown scenario"
  let status := if mode == "completed-large" then "completed" else mode
  let terminal := if status == "running" then none else some status
  let before := beforeCrash o.id o.owner terminal (mode == "completed-large")
  let expected := observedHistory before.history
  if o.id.raw.isEmpty || o.owner.raw.isEmpty || o.disk != expected then return some "wrong durable boundary"
  if o.afterStop != "running" || o.liveStatus != status || o.liveOutput != markers before.ring then
    return some "wrong precrash job"
  if o.originalRuns != 1 || o.laterRuns != 0 then return some "producer replayed"
  let recovered := step before .crash
  if o.cold.length != 2 then return some "missing reboot"
  for c in o.cold do
    if c.history != observedHistory recovered.history then return some "wrong cold history"
    if c.listed != recovered.live || c.followMissing != (retained o.id recovered).isNone || !c.killMissing then return some "stale live job"
  return none
structure JobScript where
  mode : String
  wide : Bool
  deriving FromJson

def predict (s : JobScript) : Json :=
  let terminal := if s.mode == "running" then none else some s.mode
  let before := beforeCrash ⟨"job"⟩ ⟨"session"⟩ terminal s.wide
  let cold := step before .crash
  Json.mkObj [("live",toJson (markers before.ring)), ("saved",toJson (markers cold.history.saved)),
    ("notice",toJson (markers cold.history.noticeOutput)), ("listed",toJson cold.live),
    ("missing",toJson (retained ⟨"job"⟩ cold).isNone)]

def historySteps (s : JobScript) : List Json :=
  let read := ([.append "U38_SAVED\n", .saveRead 1] : List JobRecoveryEvent).foldl step
    ⟨⟨⟨"job"⟩,⟨"session"⟩,none,[],[]⟩,true,[],1⟩
  let tail := beforeCrash ⟨"job"⟩ ⟨"session"⟩ none s.wide
  let warm := beforeCrash ⟨"job"⟩ ⟨"session"⟩ (if s.mode == "running" then none else some s.mode) s.wide
  let cold := step warm .crash
  [read,tail,warm,cold,cold,cold,cold].map fun state => Json.mkObj [
    ("saved",toJson (markers state.history.saved)), ("notice",toJson (markers state.history.noticeOutput)),
    ("status",toJson state.history.settlement), ("runs",toJson state.runs)]

def bufferView (s : JobRecoveryState) : Option (Bool × List String) :=
  if s.live then some (s.history.settlement.isNone,s.ring) else none

def bufferRefinement (initial : JobRecoveryState) : Smh.Refinement
    (⟨initial,step⟩ : Smh.Machine JobRecoveryState JobRecoveryEvent) (Model.followBuffer (bufferView initial)) where
  state := bufferView
  event | .append x => some (.append x) | .finish .. => some .finish | .crash => some .crash | .saveRead _ => none
  init := rfl
  step s e := by
    cases e <;> cases live : s.live <;> cases settled : s.history.settlement <;>
      simp [step, bufferView, Model.followBuffer, live, settled, restart]

def sessionTrace (k : Model.CardOccurrence) (id : Model.JobId) (initial : JobRecoveryState) : Smh.Refinement Model.observedSession
    (Model.followBuffer (bufferView initial)) :=
  Model.observeUnit (bufferRefinement initial) fun
    | .restart => some .crash
    | .signal j (.job job (.append x)) => if j = k ∧ job = id then some (.append x) else none
    | .signal j (.job job .finish) => if j = k ∧ job = id then some (.finish "completed" "" 0) else none
    | _ => none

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

theorem bufferRefinementInHost (initial : JobRecoveryState) :
    Model.HostSubstitution (bufferRefinement initial) :=
  Model.substituteInHost _

theorem sessionJobBufferInHost (k : Model.CardOccurrence) (job : Model.JobId) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionJobBufferExecution k job)) :=
  Model.replayInHost _

end Unit38
