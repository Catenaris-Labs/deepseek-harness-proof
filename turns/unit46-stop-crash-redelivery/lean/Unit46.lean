import Model
import Lean.Data.Json
open Lean
namespace Unit46

inductive RedeliveryPhase where | fresh | running | stopping | aborted | interrupted deriving DecidableEq
inductive RedeliveryInput where | deliver | stop | drain | crash | disconnect | reconnect
  deriving FromJson
structure RedeliveryState where
  phase : RedeliveryPhase := .fresh
  admissions : Nat := 0
  deriving Inhabited, DecidableEq

def step (s : RedeliveryState) : RedeliveryInput → RedeliveryState
  | .deliver => if s.phase == .fresh then ⟨.running,1⟩ else s
  | .stop => if s.phase == .running then {s with phase := .stopping} else s
  | .drain => if s.phase == .stopping then {s with phase := .aborted} else s
  | .crash => if s.phase == .stopping || s.phase == .running then {s with phase := .interrupted} else s
  | .disconnect | .reconnect => s

theorem admission_bound (s : RedeliveryState) (h : s.admissions ≤ 1) (events : List RedeliveryInput) :
    (events.foldl step s).admissions ≤ 1 := by
  induction events generalizing s with
  | nil => exact h
  | cons e es ih =>
    apply ih
    cases e <;> cases s with | mk p n => cases p <;> simp_all [step]

theorem redelivery_noop (s : RedeliveryState) (h : s.phase ≠ .fresh) : step s .deliver = s := by
  cases s with | mk p n => cases p <;> simp_all [step]

theorem carrier_independent (s : RedeliveryState) : step (step s .disconnect) .reconnect = s := rfl

theorem cancelled_before_crash :
    ([.deliver,.stop,.drain,.crash,.deliver] : List RedeliveryInput).foldl step {} = ⟨.aborted,1⟩ := rfl
theorem crash_before_drain :
    ([.deliver,.stop,.crash,.drain,.deliver] : List RedeliveryInput).foldl step {} = ⟨.interrupted,1⟩ := rfl

def resultCode : RedeliveryPhase → Option String
  | .aborted => some "ABORTED"
  | .interrupted => some "TOOL_OUTCOME_UNKNOWN"
  | _ => none

theorem terminal_settlement_survives_every_suffix (s : RedeliveryState) (events : List RedeliveryInput)
    (terminal : s.phase = .aborted ∨ s.phase = .interrupted) :
    events.foldl step s = s := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    rcases terminal with h | h <;> cases e <;> simpa [step, h] using ih

structure RedeliveryTrace where
  admitted : Nat
  modelRequests : Nat
  effectIds : List String
  resultCode : String
  resultSource : Nat
  callSeq : Nat
  ending : String
  lastEnding : String
  oldId : String
  restoredId : String
  deriving FromJson

def judge (mode : String) (t : RedeliveryTrace) : Option String := Id.run do
  let drained := mode == "settled"
  if !(drained || mode == "pending") then return some "mode"
  let before := [.deliver,.disconnect,.deliver,.stop]
  let inputs := before ++ (if drained then [.drain,.crash] else [.crash]) ++ [.reconnect,.deliver,.crash,.deliver]
  let s := inputs.foldl step {}
  if t.admitted != s.admissions || t.oldId.isEmpty || t.oldId != t.restoredId then return some "admission"
  if t.modelRequests != 1 || t.effectIds != ["u39-old"] then return some "replay"
  let terminal := if s.phase == .aborted then "aborted" else "interrupted"
  if t.ending != terminal || t.lastEnding != terminal then return some "terminal"
  if some t.resultCode != resultCode s.phase || t.resultSource != t.callSeq then return some "result"
  return none
def predict (drained : Bool) : List Json :=
  let middle := ([.deliver,.disconnect,.deliver,.stop] : List RedeliveryInput).foldl step {}
  let before := if drained then step middle .drain else middle
  let cold := [.crash,.reconnect,.deliver].foldl step before
  let again := [.crash,.deliver].foldl step cold
  [before,cold,again].map fun s => Json.mkObj [("users",toJson s.admissions),("code",toJson (resultCode s.phase))]

def checkpoints (ops : List RedeliveryInput) : List Json := Id.run do
  let mut state : RedeliveryState := {}
  let mut rows := []
  for op in ops do
    state := step state op
    let ends := match state.phase with
      | .aborted => ["aborted"] | .interrupted => ["interrupted"] | _ => []
    rows := rows ++ [Json.mkObj [("users", toJson state.admissions), ("requests", toJson state.admissions),
      ("calls", toJson (List.replicate state.admissions "u39-old")),
      ("effects", toJson (List.replicate state.admissions "u39-old")),
      ("codes", toJson (resultCode state.phase).toList), ("ends", toJson ends)]]
  return rows

/-- Redelivery after the fresh phase preserves the existing admission count. -/
def sharedRefinement : Smh.FnRefinement
    (fun p : Bool × Nat => Model.terminalChoice p.1 p.2 1) (fun s => (step s .deliver).admissions) where
  input := fun s => (decide (s.phase = .fresh), s.admissions)
  output := id
  agrees := by
    intro x
    cases x with | mk phase count => cases phase <;> rfl

/-- Stop, drain, crash, and reconnect preserve the original receipt across redelivery. -/
def redeliveryRefinement : Smh.Refinement
    (⟨{},step⟩ : Smh.Machine RedeliveryState RedeliveryInput) Model.receiptIndex where
  state s := decide (s.phase ≠ .fresh)
  event | .deliver => some true | _ => none
  init := rfl
  step s e := by obtain ⟨p,n⟩ := s; cases e <;> cases p <;> rfl

def sessionTrace (p : Model.PromptIdentity) : Smh.Refinement Model.observedSession
    Model.receiptIndex :=
  Model.observeUnit (redeliveryRefinement) fun
    | .submit q _ => if q.requestId = p.requestId then some .deliver else none
    | .restart => some .crash
    | _ => none

def durableReceipt (p : Model.PromptIdentity) : Smh.Refinement
    (Model.sessionProtocol {} (fun submit : Bool => if submit then .submit p true else .restart))
    Model.receiptIndex :=
  Model.receiptProjection p

theorem durableReceiptMixed (p : Model.PromptIdentity) :
    Model.promptsSlice.Tracks ((durableReceipt p).state) :=
  Model.promptsSlice.tracks _ (fun _ => rfl)

/-- With the full session alphabet, a receipt also survives claims, user
    admission to the transcript and arbitrary activity for other request IDs. -/
def receiptAcrossSession (p : Model.PromptIdentity) :
    Smh.Refinement Model.sessionMachine Model.receiptIndex := Model.receiptFor p.requestId

theorem redeliveryRefinementInHost :
    Model.HostSubstitution (redeliveryRefinement) :=
  Model.substituteInHost _

theorem durableReceiptInHost (p : Model.PromptIdentity) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (receiptAcrossSession p)) :=
  Model.replayInHost _

end Unit46
