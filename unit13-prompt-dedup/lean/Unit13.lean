import Lean.Data.Json

open Lean

namespace Unit13

inductive Phase | unseen | pending | claimed | executed | removed
  deriving DecidableEq

inductive Receipt | accepted | rejected
  deriving DecidableEq

structure Entry where
  phase : Phase := .unseen
  insertions : Nat := 0
  claims : Nat := 0
  executions : Nat := 0
  deriving DecidableEq

/-- Finish preparation against the current entry. Preparation can overlap, so
the decision to insert is made here, after any asynchronous validation. -/
def admit (s : Entry) (valid : Bool) : Entry × Receipt :=
  if s.phase = .unseen then
    if valid then (⟨.pending, s.insertions + 1, s.claims, s.executions⟩, .accepted)
    else (s, .rejected)
  else (s, .accepted)

def claim (s : Entry) : Entry :=
  if s.phase = .pending then { s with phase := .claimed, claims := s.claims + 1 } else s

def execute (s : Entry) : Entry :=
  if s.phase = .claimed then { s with phase := .executed, executions := s.executions + 1 } else s

def remove (s : Entry) : Entry :=
  if s.phase = .pending then { s with phase := .removed } else s

inductive Action | submit (valid : Bool) | claim | execute | remove

def step (s : Entry) : Action → Entry
  | .submit valid => (admit s valid).1
  | .claim => claim s
  | .execute => execute s
  | .remove => remove s

def consistent (s : Entry) : Prop :=
  match s.phase with
  | .unseen => s.insertions = 0 ∧ s.claims = 0 ∧ s.executions = 0
  | .pending | .removed => s.insertions = 1 ∧ s.claims = 0 ∧ s.executions = 0
  | .claimed => s.insertions = 1 ∧ s.claims = 1 ∧ s.executions = 0
  | .executed => s.insertions = 1 ∧ s.claims = 1 ∧ s.executions = 1

theorem valid_admission_is_idempotent (s : Entry) :
    admit (admit s true).1 true = admit s true := by
  by_cases h : s.phase = .unseen <;> simp [admit, h]

theorem absent_invalid_request_has_no_effect (s : Entry) (h : s.phase = .unseen) :
    admit s false = (s, .rejected) := by
  simp [admit, h]

/-- A lost receipt has no effect on Host state. The same accepted identity
still gets an accepted receipt after it has left the pending queue. -/
theorem retry_after_claim_or_execution_is_read_only (s : Entry)
    (h : s.phase = .claimed ∨ s.phase = .executed ∨ s.phase = .removed) (valid : Bool) :
    admit s valid = (s, .accepted) := by
  rcases h with h | h | h <;> simp [admit, h]

theorem step_preserves_consistency (s : Entry) (op : Action) (h : consistent s) :
    consistent (step s op) := by
  cases s with
  | mk phase ins cl ex =>
    cases op with
    | submit valid =>
      cases valid <;> cases phase <;> simp [consistent, step, admit] at h ⊢ <;> omega
    | claim => cases phase <;> simp [consistent, step, claim] at h ⊢ <;> omega
    | execute => cases phase <;> simp [consistent, step, execute] at h ⊢ <;> omega
    | remove => cases phase <;> simp [consistent, step, remove] at h ⊢ <;> omega

theorem replay_preserves_consistency (ops : List Action) (s : Entry) (h : consistent s) :
    consistent (ops.foldl step s) := by
  induction ops generalizing s with
  | nil => exact h
  | cons op rest ih => exact ih (step s op) (step_preserves_consistency s op h)

theorem repeated_delivery_never_inserts_or_executes_twice (ops : List Action) :
    let s := ops.foldl step ({} : Entry)
    s.insertions ≤ 1 ∧ s.claims ≤ 1 ∧ s.executions ≤ 1 := by
  intro s
  have h : consistent s := replay_preserves_consistency ops {} (by simp [consistent])
  unfold consistent at h
  split at h <;> omega

structure RequestKey where
  session : String
  requestId : String
  deriving DecidableEq

def update (entries : RequestKey → Entry) (key : RequestKey) (op : Action) : RequestKey → Entry :=
  fun current => if current = key then step (entries current) op else entries current

theorem one_request_does_not_change_another (entries : RequestKey → Entry)
    (key other : RequestKey) (op : Action) (different : other ≠ key) :
    update entries key op other = entries other := by
  simp [update, different]

inductive Scenario | concurrent | retryRunning | retryCompleted | distinct | invalidAttachment
  deriving DecidableEq, FromJson

structure Checkpoint where
  insertions : Nat
  userMessages : Nat
  fileExecutions : Nat
  deriving DecidableEq, FromJson

structure Output where
  receipts : List Bool
  simultaneousPreparations : Nat
  firstReceiptLost : Bool
  beforeRetry : Option Checkpoint
  insertions : List Nat
  userMessages : List Nat
  turnStarts : Nat
  completedTurns : Nat
  toolCalls : Nat
  successfulResults : Nat
  fileExecutions : Nat
  browserResults : Nat
  deriving FromJson

def single (ops : List Action) : Entry := ops.foldl step {}

def judge (scenario : Scenario) (out : Output) : Option String := do
  let delivered : List Action := [.submit true, .claim, .execute]
  let expected := match scenario with
    | .concurrent => [single (Action.submit true :: delivered)]
    | .retryRunning => [single [.submit true, .claim, .submit true, .execute]]
    | .retryCompleted => [single (delivered ++ [Action.submit true])]
    | .distinct => [single delivered, single delivered]
    | .invalidAttachment => [single [.submit false]]
  let retries := scenario = .retryRunning || scenario = .retryCompleted
  let concurrent := scenario = .concurrent || scenario = .distinct
  let expectedReceipts := if scenario = .invalidAttachment then [false] else [true, true]
  let checkpoint : Option Checkpoint := match scenario with
    | .retryRunning => some ⟨1, 1, 0⟩
    | .retryCompleted => some ⟨1, 1, 1⟩
    | _ => none
  if out.receipts != expectedReceipts || out.firstReceiptLost != retries
      || out.simultaneousPreparations != (if concurrent then 2 else 0)
      || out.beforeRetry != checkpoint then
    return "the observed transport, preparation interleaving, or retry checkpoint does not match"
  if out.insertions != expected.map Entry.insertions || out.userMessages != expected.map Entry.claims then
    return "a Host inbox insertion or admitted user message was lost or duplicated"
  let turns := (expected.map Entry.claims).sum
  let effects := (expected.map Entry.executions).sum
  if out.turnStarts != turns || out.completedTurns != turns || out.browserResults != turns
      || out.toolCalls != effects || out.successfulResults != effects || out.fileExecutions != effects then
    return "turns, tool results, visible completion, or actual tool execution count did not agree"
  none

end Unit13
