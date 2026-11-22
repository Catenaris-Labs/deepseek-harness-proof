import Lean.Data.Json

open Lean

namespace Unit21

inductive CallState | requested | recorded | result (value : String)
  deriving DecidableEq

inductive End | openTurn | interrupted | completed
  deriving DecidableEq

inductive Result | notStarted | unknown | saved (value : String)
  deriving DecidableEq

def outcome : CallState → Result
  | .requested => .notStarted
  | .recorded => .unknown
  | .result value => .saved value

structure Turn where
  ending : End := .openTurn
  openStep : Bool := true
  calls : List (String × CallState) := []
  effects : List String := []
  users : List String := []
  repairs : List (String × Result) := []
  deriving DecidableEq

def closeInterrupted (turn : Turn) : Turn :=
  if turn.ending = .openTurn then
    { turn with
      ending := .interrupted
      openStep := false
      repairs := turn.calls.filterMap fun (id, call) =>
        match call with
        | .result _ => none
        | pending => some (id, outcome pending) }
  else turn

theorem recorded_without_result_remains_unknown : outcome .recorded = .unknown := by rfl

theorem proposed_without_record_is_not_started : outcome .requested = .notStarted := by rfl

theorem recovery_keeps_durable_result (value : String) : outcome (.result value) = .saved value := by rfl

theorem recovery_keeps_calls_and_users (turn : Turn) :
    (closeInterrupted turn).calls = turn.calls ∧ (closeInterrupted turn).users = turn.users := by
  by_cases h : turn.ending = .openTurn <;> simp [closeInterrupted, h]

theorem recovery_has_no_tool_side_effect (turn : Turn) :
    (closeInterrupted turn).effects = turn.effects := by
  by_cases h : turn.ending = .openTurn <;> simp [closeInterrupted, h]

theorem crash_closes_open_turn_and_step (turn : Turn) (openEnd : turn.ending = .openTurn) :
    (closeInterrupted turn).ending = .interrupted ∧ (closeInterrupted turn).openStep = false := by
  simp [closeInterrupted, openEnd]

theorem recovery_does_not_modify_completed_turn (turn : Turn) (closed : turn.ending = .completed) :
    closeInterrupted turn = turn := by simp [closeInterrupted, closed]

theorem repeating_recovery_is_idempotent (turn : Turn) :
    closeInterrupted (closeInterrupted turn) = closeInterrupted turn := by
  by_cases h : turn.ending = .openTurn <;> simp [closeInterrupted, h]

theorem repair_never_fabricates_a_successful_tool_result (turn : Turn)
    (openEnd : turn.ending = .openTurn) (id value : String) :
    (id, Result.saved value) ∉ (closeInterrupted turn).repairs := by
  simp only [closeInterrupted, openEnd, ite_true, List.mem_filterMap]
  rintro ⟨⟨key, state⟩, _, repair⟩
  cases state <;> simp [outcome] at repair

theorem same_durable_call_has_same_unknown_result_before_and_after_effect
    (first second : Turn) (sameEnd : first.ending = second.ending) (sameCalls : first.calls = second.calls) :
    (closeInterrupted first).repairs = (closeInterrupted second).repairs ∨ first.ending ≠ .openTurn := by
  by_cases h : first.ending = .openTurn
  · simp [closeInterrupted, h, ← sameEnd, sameCalls]
  · exact Or.inr h

inductive Admission | queued | claimed | admitted
  deriving DecidableEq

/-- A recorded claim is still recoverable work until the consuming user
message is committed. Its request and message identities remain the same. -/
def restoreAdmission : Admission → Admission
  | .claimed => .queued
  | state => state

theorem unclaimed_input_stays_queued : restoreAdmission .queued = .queued := by rfl

theorem claim_without_durable_admission_remains_recoverable :
    restoreAdmission .claimed = .queued := by rfl

theorem admitted_input_is_not_requeued : restoreAdmission .admitted = .admitted := by rfl

inductive Scenario | queued | claimed | beforeEffect | afterEffect | afterResult
  deriving DecidableEq, FromJson

structure Observation where
  beforeEffects : List String
  recoveredEffects : List String
  afterWakeEffects : List String
  beforeUsers : List String
  lastUsers : List String
  recoveredQueue : List String
  recoveredResults : List (String × String)
  nextModelUsers : List String
  nextModelResults : List (String × String)
  repairEnds : List String
  passiveReadPreservedDisk : Bool
  prefixUnchanged : Bool
  repairIdempotent : Bool
  sameRequestAccepted : Bool
  restartModelRequests : Nat
  crashes : Nat
  deriving FromJson

def encodeResult : Result → String
  | .notStarted => "TOOL_NOT_STARTED"
  | .unknown => "TOOL_OUTCOME_UNKNOWN"
  | .saved result => result

def judge (scenario : Scenario) (out : Observation) : Option String := do
  let effects := match scenario with
    | .beforeEffect => ["prior"]
    | .afterEffect => ["prior", "target"]
    | .afterResult => ["prior", "target", "tail"]
    | _ => []
  let users := match scenario with
    | .queued => ["U21_LEAD"]
    | .claimed => []
    | _ => ["U21_TOOL"]
  let calls := match scenario with
    | .beforeEffect | .afterEffect =>
      [("u21-prior", CallState.result "prior"), ("u21-target", .recorded), ("u21-tail", .requested)]
    | .afterResult =>
      [("u21-prior", CallState.result "prior"), ("u21-target", .result "target"), ("u21-tail", .result "tail")]
    | _ => []
  let expected := calls.map fun (id, call) => (id, encodeResult (outcome call))
  if !out.passiveReadPreservedDisk || !out.prefixUnchanged || !out.repairIdempotent
      || !out.sameRequestAccepted || out.crashes != 2 || out.repairEnds != ["interrupted"] then
    return "physical recovery, log preservation, or idempotent terminal repair was not demonstrated"
  if out.beforeEffects != effects || out.recoveredEffects != effects || out.afterWakeEffects != effects
      || out.restartModelRequests != 0 then
    return "recovery lost an existing effect or automatically replayed work"
  if out.beforeUsers != users || out.recoveredResults != expected || out.nextModelResults != expected then
    return "durable user messages or tool outcomes were missing or misclassified"
  let pending := match scenario with
    | .queued => if restoreAdmission .queued = .queued then ["U21_QUEUED"] else []
    | .claimed => if restoreAdmission .claimed = .queued then ["U21_CLAIMED"] else []
    | _ => []
  if out.recoveredQueue != pending || out.lastUsers != users ++ pending ++ ["U21_WAKE"]
      || out.nextModelUsers != users ++ pending ++ ["U21_WAKE"] then
    return "a durably accepted prompt without a user/message must remain recoverable"
  none

end Unit21
