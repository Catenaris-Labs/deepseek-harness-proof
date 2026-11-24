import Model
import Lean.Data.Json
open Lean
namespace Unit42

inductive RetryPhase where | active | stopped | failed (code : String) | completed
  deriving DecidableEq, FromJson

def settle (p ending : RetryPhase) := if p = .active then ending else p
def manual : RetryPhase → Bool
  | .failed code => ["RATE_LIMIT","SERVER","TIMEOUT","TRANSPORT","EMPTY_RESPONSE","STREAM_CLOSED"].contains code
  | _ => false

theorem stop_first (code : String) : settle (settle .active .stopped) (.failed code) = .stopped := rfl
theorem failure_first (code : String) : settle (settle .active (.failed code)) .stopped = .failed code := rfl
theorem stopped_not_eligible : manual .stopped = false := rfl
theorem completed_not_eligible : manual .completed = false := rfl
theorem timeout_eligible : manual (.failed "TIMEOUT") = true := by decide

/-- Durable evidence for a manual continuation. An ending sequence is exposed
    only when the last request step failed after a qualifying user admission. -/
inductive JournalEvent
  | turnStart | stepStart | assistantMessage | attempt
  | message (kind : String) (appended nonempty : Bool)
  | endTurn (phase : RetryPhase)
  | unrelated
  deriving FromJson

structure Facts where
  admitted : Bool := false
  failedAttempt : Bool := false
  ending : Option Nat := none
  deriving DecidableEq, ToJson

def applyJournal (s : Facts) (seq : Nat) : JournalEvent → Facts
  | .turnStart => {}
  | .stepStart | .assistantMessage => {s with failedAttempt := false}
  | .attempt => {s with failedAttempt := true}
  | .message kind appended nonempty =>
    let eligible := (kind == "user" && nonempty) || (kind == "retry" && !nonempty)
    {s with admitted := s.admitted || (appended && eligible)}
  | .endTurn phase =>
    {ending := if s.admitted && s.failedAttempt && manual phase then some seq else none}
  | .unrelated => s

theorem retry_ending_iff (s : Facts) (seq : Nat) (phase : RetryPhase) :
    (applyJournal s seq (.endTurn phase)).ending = some seq ↔
      s.admitted = true ∧ s.failedAttempt = true ∧ manual phase = true := by
  cases a : s.admitted <;> cases b : s.failedAttempt <;> cases c : manual phase <;>
    simp [applyJournal, a, b, c]

theorem new_step_invalidates_old_failure (s : Facts) (seq : Nat) (phase : RetryPhase) :
    (applyJournal (applyJournal s seq .stepStart) (seq + 1) (.endTurn phase)).ending = none := by simp [applyJournal]

def replayJournal (events : List JournalEvent) : Facts :=
  events.zipIdx.foldl (fun s (event, seq) => applyJournal s seq event) {}

/-- A manual retry starts a fresh attempt only from an eligible terminal.
    Retrying while active or after success cannot admit another input. -/
structure Session where
  phase : RetryPhase
  turns : Nat
  users : List String
  deriving DecidableEq

def requestRetry (s : Session) (input : String) : Session :=
  if manual s.phase then ⟨.active, s.turns + 1, s.users ++ [input]⟩ else s

theorem duplicate_retry_admits_at_most_once (s : Session) (a b : String) :
    requestRetry (requestRetry s a) b = requestRetry s a := by
  by_cases h : manual s.phase = true
  · simp only [requestRetry, h, ite_true]
    rfl
  · simp [requestRetry, h]
/-- A repeated RPC reports the previous acceptance even after the new turn
    has settled. Keep the receipt independently of eligibility of the turn. -/
structure RetryLog where
  session : Session
  receipts : List Model.PromptRequestId

def submit (s : RetryLog) (id : Model.PromptRequestId) : RetryLog × Bool :=
  if id ∈ s.receipts then (s, true)
  else if manual s.session.phase then
    (⟨requestRetry s.session "retry", id :: s.receipts⟩, true)
  else (s, false)

theorem recorded_retry_is_read_only_in_any_phase (s : RetryLog) (id : Model.PromptRequestId) (phase : RetryPhase)
    (recorded : id ∈ s.receipts) :
    let later := { s with session.phase := phase }
    submit later id = (later, true) := by simp [submit, recorded]

structure ManualRetryTrace where
  endings : List String
  users : List String
  requests : Model.ModelRequestCount
  retryAdmitted : Bool
  finalRefused : Bool
  deriving FromJson

def judge (mode : String) (t : ManualRetryTrace) : Option String := Id.run do
  let stopped := mode == "stop-first"
  if !["stop-first","server-first","timeout"].contains mode then return some "mode"
  let code := if mode == "timeout" then "TIMEOUT" else "SERVER"
  let phase := if stopped then settle (settle .active .stopped) (.failed code) else settle (settle .active (.failed code)) .stopped
  let facts := replayJournal [.turnStart, .message "user" true true, .stepStart, .attempt, .endTurn phase]
  if t.retryAdmitted != facts.ending.isSome then return some "admission"
  let (after, accepted) := submit ⟨⟨phase, 1, ["user"]⟩, []⟩ ⟨"retry-id"⟩
  let lastPhase := if accepted then RetryPhase.completed else phase
  let closed := {after with session.phase := lastPhase}
  let (again, _) := submit closed ⟨"retry-id"⟩
  if t.retryAdmitted != accepted || t.finalRefused == (submit again ⟨"fresh-id"⟩).2 then return some "admission"
  if t.endings != (if stopped then ["aborted"] else [code,"completed"]) then return some "terminal"
  if t.requests != again.session.turns then return some "request count"
  if t.users != again.session.users then return some "duplicate input"
  return none
inductive RpcStep | admitted | cancel | timeout | server | retry | repeatRetry | complete | fresh
  deriving FromJson

def rpcSteps (ops : List RpcStep) : List Json := Id.run do
  let mut log : RetryLog := ⟨⟨.active,1,["user"]⟩,[]⟩
  let mut endings : List String := []
  let mut rows := []
  for op in ops do
    let mut receipt : Option Bool := none
    match op with
    | .retry | .repeatRetry | .fresh =>
      let id := match op with | .fresh => ⟨"fresh"⟩ | _ => ⟨"retry"⟩
      let (next, accepted) := submit log id
      receipt := some accepted
      log := next
    | .admitted => receipt := some true
    | _ =>
      let ending := match op with
        | .cancel => RetryPhase.stopped
        | .timeout => .failed "TIMEOUT"
        | .server => .failed "SERVER"
        | _ => .completed
      let updated := settle log.session.phase ending
      if log.session.phase != updated then
        endings := endings ++ [match updated with
          | .stopped => "aborted" | .failed code => code | .completed => "completed" | .active => "active"]
      log := {log with session.phase := updated}
    rows := rows ++ [Json.mkObj [("receipt", toJson receipt), ("users", toJson log.session.users),
      ("endings", toJson endings), ("requests", toJson log.session.turns)]]
  return rows

/-- A terminal turn ignores later attempts to resettle it. -/
def sharedRefinement (p : RetryPhase) : Smh.FnRefinement
    (Model.terminalChoice (decide (p = .active)) p) (settle p) where
  input := id
  output := id
  agrees := by
    intro x
    simp [settle, Model.terminalChoice]

def endingChoice : RetryPhase → Option RetryPhase
  | .active => none | other => some other

def terminalRefinement : Smh.Refinement (⟨.active,settle⟩ : Smh.Machine RetryPhase RetryPhase)
    (Model.firstDecision (α := RetryPhase) none) where
  state := endingChoice
  event := endingChoice
  init := rfl
  step s e := by cases s <;> cases e <;> rfl

def sessionTrace (k : Model.CardOccurrence) : Smh.Refinement Model.observedSession
    (Model.firstDecision (α := RetryPhase) none) :=
  Model.observeUnit (terminalRefinement) fun
    | .stop j => if j = k then some .stopped else none
    | .finish j _ => if j = k then some .completed else none
    | _ => none

theorem stop_discards_uncommitted_proposals (s : Model.SessionState) (k : Model.CardOccurrence)
    (openAttempt : (s.surfaces k).stream.phase = .open) :
    let cut := Model.sessionMachine.runFrom s [.stop k,.signal k (.stream .retry),.signal k (.stream .run)]
    (cut.surfaces k).stream.executed = (s.surfaces k).stream.executed ∧
      (cut.surfaces k).stream.pending = [] := by
  simp [Model.sessionMachine,Smh.Machine.runFrom,Model.sessionStep,Model.surfaceStep,Model.putAt,
    Model.closeSurface,Model.streamBuffer,openAttempt]

def retryBuffer (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol {} (fun e => .signal k (Model.SurfaceOp.stream e))) Model.streamBuffer :=
  Model.surfaceProjection k _ Model.CallSurface.stream Model.SurfaceOp.stream (rfl) (by intros; rfl)

theorem retryBufferMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks ((retryBuffer k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

def retryBufferExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine Model.streamBuffer :=
  Model.attemptChannel.project k

theorem terminalRefinementInHost :
    Model.HostSubstitution (terminalRefinement) :=
  Model.substituteInHost _

theorem retryBufferInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (retryBufferExecution k)) :=
  Model.replayInHost _

end Unit42
