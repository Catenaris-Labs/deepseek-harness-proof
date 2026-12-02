import Model
import Lean.Data.Json

/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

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

/-- The implementation the model follows: the original `2e39e70`, or the fixed fork `254a15c`. -/
inductive Variant | original | fixed
  deriving DecidableEq

/-- Writable resume of a Session after a crash. The original resumes the Session and records
nothing for its jobs (`jobs-local` resume at `2e39e70`). The fork's fix (`805a09f`, "Settle
interrupted local jobs on writable resume") appends one `interrupted` settlement for a
registration the crash left open; a settled registration is left as it is. -/
def adopt : Variant → JobRecoveryState → JobRecoveryState
  | .original, s => s
  | .fixed, s => if s.history.settlement.isNone then { s with history.settlement := some "interrupted" } else s

/-- A follow operation requires a live record even when history contains its ID. -/
def retained (id : Model.JobId) (s : JobRecoveryState) : Option (List String) :=
  Model.acceptedValue (s.live && s.history.id == id) s.ring

/-- The fixture uses only stdout, never evicts output before the consuming
    read and does not set a per-job output cap. Saved chunks therefore give
    the model cursor; follow reads leave that cursor unchanged. -/
def unread (s : JobRecoveryState) := s.ring.drop s.history.saved.length

def inlineOutput (limit : Nat) (header : String) (ring remaining : List String) : List String :=
  let body := String.join remaining
  let notice := header ++ (if body.isEmpty then ". No new output." else ". Output:\n" ++ (body.dropSuffix "\n").toString)
  if 0 < limit ∧ (String.join ring).utf8ByteSize ≤ limit ∧ notice.utf8ByteSize ≤ limit then remaining else []

/-- `stopTurn` is the user stopping the Turn that started the job: the original's Turn
cancellation does not reach `jobs-local`, whose jobs belong to the Session. -/
inductive JobRecoveryEvent | append (chunk : String) | saveRead (count : Nat)
  | finish (status header : String) (budget : Nat) | crash | stopTurn

def step (s : JobRecoveryState) : JobRecoveryEvent → JobRecoveryState
  | .crash => restart s
  | .stopTurn => s
  | .append x => if s.live && s.history.settlement.isNone then {s with ring := s.ring ++ Model.jobChunk x} else s
  | .saveRead count =>
    if s.live then {s with history.saved := s.history.saved ++ (unread s).take count} else s
  | .finish status header limit =>
    if s.live && s.history.settlement.isNone then
      {s with history.settlement := some status, history.noticeOutput := inlineOutput limit header s.ring (unread s)}
    else s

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

end Unit38
