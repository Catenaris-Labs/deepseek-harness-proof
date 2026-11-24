import Model
import Lean.Data.Json

/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Unit42

inductive RetryPhase where | active | stopped | failed (code : String) | completed
  deriving DecidableEq, FromJson

def settle (p ending : RetryPhase) := if p = .active then ending else p

def manual : RetryPhase → Bool
  | .failed code => ["RATE_LIMIT","SERVER","TIMEOUT","TRANSPORT","EMPTY_RESPONSE","STREAM_CLOSED"].contains code
  | _ => false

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

def endingChoice : RetryPhase → Option RetryPhase
  | .active => none | other => some other

end Unit42
