import ApprovalRace
import DshLiveApproval
import «WebApprovalProgram.types»

namespace HarnessSecurity.WebApproval
open ApprovalRace DshLiveApproval Pure

/-- JS object identity at the registered Cordis listener. -/
structure Scope where
  carrier : Option Nat
  agent : Option Nat
  pushed : Bool

inductive Origin where
  | web (value : String)
  | next
  | failed
  | waiting
  deriving DecidableEq, Repr

/-- One attempt to complete a pending gateway event. A reply ignored by
    the gateway supplies no new answer to this forwarding invocation. -/
def origin (scope : Scope) (answer : Option Replies.Answer) : Origin :=
  let route := webForwardRoute scope.carrier.isSome scope.agent.isSome (scope.carrier == scope.agent) scope.pushed
  if route = "next" then .next else if route = "failed" then .failed else
    match answer with
    | none => .waiting
    | some .rejected => .failed
    | some .next => if webUsesValue "next" then .web "" else .next
    | some (.result v) => if webUsesValue "result" then .web v else .next

def forwarded (s : Scope) : Prop := ∃ agent, s.carrier = some agent ∧ s.agent = some agent ∧ s.pushed = true

theorem web_value_iff (s : Scope) (answer : Option Replies.Answer) (v : String) :
    origin s answer = .web v ↔ forwarded s ∧ answer = some (.result v) := by
  obtain ⟨c,a,p⟩ := s
  cases c <;> cases a <;> cases p <;> cases answer with
  | none => simp [origin,forwarded,webForwardRoute] <;> grind
  | some ans =>
    cases ans <;> simp [origin,forwarded,webForwardRoute,webUsesValue] <;> grind

theorem next_iff (s : Scope) (answer : Option Replies.Answer) :
    origin s answer = .next ↔ s.carrier = none ∨
      ∃ a, s.carrier = some a ∧ s.agent = some a ∧
        (s.pushed = false ∨ answer = some .next) := by
  obtain ⟨c,a,p⟩ := s
  cases c <;> cases a <;> cases p <;> cases answer with
  | none => simp [origin,webForwardRoute] <;> grind
  | some ans => cases ans <;> simp [origin,webForwardRoute,webUsesValue] <;> grind

inductive Tick where
  | normalize
  | deliver
  | abort
  deriving DecidableEq, Repr

/-- Only the source's completion determines what can be normalized. The
    continuation may supply a value, reject, or remain pending. -/
inductive Completion where
  | value (raw : String)
  | failed
  | waiting
  deriving DecidableEq, Repr

def completion (source : Origin) (downstream : Completion) : Completion :=
  match source with
  | .web v => .value v
  | .next => downstream
  | .failed => .failed
  | .waiting => .waiting

def event (c : Completion) : Tick → Option ApprovalRace.Event
  | .deliver => some .deliver
  | .abort => some .abort
  | .normalize => match c with
    | .value v => some (.answer v)
    | .failed => some .failed
    | .waiting => none

structure Attempt where
  scope : Scope
  key : String
  live : State
  submit : DshSdkDispatch.Submission
  downstream : Completion

def Attempt.source (a : Attempt) := origin a.scope (advance a.key a.live (.reply a.submit)).2

/-- Inspect the active client map and the delivery set as they were at this
    RPC. Public client IDs alone do not establish delivery or peer identity. -/
def ownerGrant (a : Attempt) : Prop :=
  ∃ n c cs, a.live.clients.find? (fun row => row.2.id == a.submit.clientId) = some (n,c) ∧
    a.live.deliveries = some cs ∧ n ∈ cs ∧ c.peer = a.submit.caller ∧ a.submit.aborted = false ∧
    a.submit.interactions = "answer" ∧ a.submit.kind = "owner" ∧ a.submit.eventId = a.key ∧
    a.submit.answer = .result "allowed-once"

theorem grant_origin_iff (a : Attempt) :
    completion a.source a.downstream = .value "allowed-once" ↔
      (forwarded a.scope ∧ ownerGrant a) ∨ (a.source = .next ∧ a.downstream = .value "allowed-once") := by
  have owner : (advance a.key a.live (.reply a.submit)).2 = some (.result "allowed-once") ↔ ownerGrant a := by
    rw [allowed_reply_iff]
    simp [ownerGrant]
  have web : a.source = .web "allowed-once" ↔ forwarded a.scope ∧ ownerGrant a :=
    (web_value_iff ..).trans (and_congr_right fun _ => owner)
  rw [← web]
  cases a.source <;> simp [completion]

structure Checks where
  turn : Bool
  asked : Bool
  decided : Bool
  service : Bool
  agent : Bool
  early : Bool
  guardDenied : Bool
  caller : Bool
  late : Bool
  policy : String

def history (a : Attempt) (ticks : List Tick) :=
  ticks.filterMap (event (completion a.source a.downstream))

def run (a : Attempt) (ticks : List Tick) (c : Checks) (log middle : List Lean.Json)
    (q : ApprovalLog.Ask) (ta td : Lean.Json) :=
  let rows := publish log middle q ta td c.turn c.asked c.decided
    (ApprovalRace.decide true c.early c.policy (history a ticks))
  (rows.1, dispatch c.service c.agent rows.2 c.guardDenied c.caller c.late)

/-- Classify every successful dispatch in this Web listener invocation.
    Fallthrough is a separate authority, even with the listener installed. -/
theorem dispatch_origin (a : Attempt) (ticks : List Tick) (c : Checks) (log middle : List Lean.Json)
    (q : ApprovalLog.Ask) (ta td : Lean.Json) (hit : (run a ticks c log middle q ta td).2 = true) :
    ((forwarded a.scope ∧ ownerGrant a) ∨ (a.source = .next ∧ a.downstream = .value "allowed-once")) ∧
    (run a ticks c log middle q ta td).1 = log ++ [ApprovalLog.askedRow q log.length ta] ++ middle ++
      [ApprovalLog.decidedRow q.id "allowed-once" (log.length + 1 + middle.length) td] := by
  have entered := dispatched_answer_origin log middle q ta td c.turn c.asked c.decided c.service c.agent
    c.early c.guardDenied c.caller c.late c.policy (history a ticks) hit
  obtain ⟨pre,between,post,order,_,_⟩ := entered
  have mem : ApprovalRace.Event.answer "allowed-once" ∈ history a ticks := by simp [order]
  obtain ⟨tick,_,mark⟩ := List.mem_filterMap.mp mem
  have returned : completion a.source a.downstream = .value "allowed-once" := by
    cases tick <;> cases h : completion a.source a.downstream <;> simp_all [event]
  exact ⟨(grant_origin_iff a).mp returned, dispatched_audit_pair log middle q ta td c.turn c.asked c.decided
    c.service c.agent c.early true c.guardDenied c.caller c.late c.policy (history a ticks) hit⟩

theorem dispatch_owner_of_non_granting_next (a : Attempt) (ticks : List Tick) (c : Checks) (log middle : List Lean.Json)
    (q : ApprovalLog.Ask) (ta td : Lean.Json) (fallback : a.downstream ≠ .value "allowed-once")
    (hit : (run a ticks c log middle q ta td).2 = true) : forwarded a.scope ∧ ownerGrant a := by
  exact (dispatch_origin a ticks c log middle q ta td hit).1.resolve_right (fun h => fallback h.2)

/-- Install the fixed native terminal as the next handler. This models the
    default at the end of the chain; extra registered handlers use dispatch_origin. -/
def nativeTerminal (a : Attempt) : Attempt := {a with downstream := .value webDefaultAnswer}

/-- Exactly which schedules deliver a normalized grant before cancellation,
    when no early check has already closed the request. -/
def timelyGrant (ticks : List Tick) : Prop :=
  let events := ticks.filterMap (event (.value "allowed-once"))
  ∃ pre post, events = pre ++ .deliver :: post ∧ scan true none pre = none ∧
    pre.foldl update none = some "allowed-once"

theorem native_dispatch_iff (a : Attempt) (ticks : List Tick) (c : Checks) (log middle : List Lean.Json)
    (q : ApprovalLog.Ask) (ta td : Lean.Json) :
    (run (nativeTerminal a) ticks c log middle q ta td).2 = true ↔
    forwarded a.scope ∧ ownerGrant a ∧ c.service = true ∧ c.agent = true ∧ c.turn = true ∧
    c.asked = true ∧ c.decided = true ∧ c.guardDenied = false ∧ c.late = false ∧
    c.early = false ∧ c.policy ≠ "never" ∧ timelyGrant ticks := by
  have fallback : (nativeTerminal a).downstream ≠ .value "allowed-once" := by simp [nativeTerminal,webDefaultAnswer]
  have raw (originOK : forwarded a.scope ∧ ownerGrant a) :
      completion (nativeTerminal a).source (nativeTerminal a).downstream = .value "allowed-once" :=
    (grant_origin_iff (nativeTerminal a)).mpr (.inl originOK)
  have gate := asked_dispatch_iff log middle q ta td c.turn c.asked c.decided c.service c.agent
    c.early c.guardDenied c.caller c.late c.policy (history (nativeTerminal a) ticks)
  constructor
  · intro hit
    have originOK := dispatch_owner_of_non_granting_next (nativeTerminal a) ticks c log middle q ta td fallback hit
    exact ⟨originOK.1,originOK.2,by simpa only [history,raw originOK,timelyGrant] using gate.mp hit⟩
  · rintro ⟨scope,owner,checks⟩
    apply gate.mpr
    simpa only [history,raw ⟨scope,owner⟩,timelyGrant] using checks

/-- Within a result frame only a JSON string can equal a member of the
    service's string vocabulary. Empty string also normalizes to unavailable. -/
def wireText : Option Lean.Json → String
  | some (.str raw) => raw
  | _ => ""

theorem wire_grant_iff (value : Option Lean.Json) :
    dshNormalAnswer (wireText value) = "allowed-once" ↔ value = some (.str "allowed-once") := by
  cases value with
  | none => simp [wireText,dshNormalAnswer]
  | some j =>
    cases j <;> simp [wireText,dshNormalAnswer]
    split <;> simp_all

def withResult (a : Attempt) (value : Option Lean.Json) : Attempt :=
  {a with submit := {a.submit with answer := .result (wireText value)}}

theorem native_result_value (a : Attempt) (value : Option Lean.Json) (ticks : List Tick)
    (c : Checks) (log middle : List Lean.Json) (q : ApprovalLog.Ask) (ta td : Lean.Json)
    (hit : (run (nativeTerminal (withResult a value)) ticks c log middle q ta td).2 = true) :
    value = some (.str "allowed-once") := by
  have owner := ((native_dispatch_iff (withResult a value) ticks c log middle q ta td).mp hit).2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,yes⟩ := owner
  have text : wireText value = "allowed-once" := by simpa [withResult] using yes
  apply (wire_grant_iff value).mp
  simp [text,dshNormalAnswer]

end HarnessSecurity.WebApproval
