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

inductive AdmissionOp | beginA | beginB | finishA | finishB | retryA | invalidA | claim | removeA | reopen
  deriving FromJson

structure AdmissionTrace where
  sameId : Bool
  ops : List AdmissionOp
  deriving FromJson

private inductive Key | a | b deriving DecidableEq

private def Key.label : Key → String | .a => "a" | .b => "b"

private structure Admissions where
  entries : Key → Entry := fun _ => {}
  queue : List Key := []
  preparing : List Key := []

private def Admissions.put (s : Admissions) (key : Key) (entry : Entry) : Admissions :=
  { s with entries := fun k => if k = key then entry else s.entries k }

/-- Completion checks the current entry, even if both requests started while
the queue was empty. `slot` identifies an RPC and `key` identifies a prompt. -/
private def admissionStep (sameId : Bool) (s : Admissions) (op : AdmissionOp) : Admissions × String :=
  let keyOf := fun slot => if sameId then Key.a else slot
  let submit := fun (s : Admissions) (key : Key) (valid : Bool) =>
    let previous := s.entries key
    let (entry, receipt) := admit previous valid
    let queue := if entry.insertions > previous.insertions then s.queue ++ [key] else s.queue
    ({ s.put key entry with queue }, if receipt = .accepted then "accepted" else "session/attachment-invalid")
  match op with
  | .beginA | .beginB =>
    let slot := match op with | .beginB => Key.b | _ => .a
    if (s.entries (keyOf slot)).phase = .unseen then
      ({ s with preparing := s.preparing ++ [slot] }, "preparing")
    else (s, "accepted")
  | .finishA | .finishB =>
    let slot := match op with | .finishB => Key.b | _ => .a
    if s.preparing.contains slot then
      submit { s with preparing := s.preparing.erase slot } (keyOf slot) true
    else (s, "not-preparing")
  | .retryA => submit s .a true
  | .invalidA => submit s .a false
  | .claim =>
    match s.queue with
    | [] => (s, "empty")
    | key :: rest => ({ s.put key (claim (s.entries key)) with queue := rest }, key.label)
  | .removeA =>
    let result := if s.queue.contains .a then "removed" else "absent"
    ({ s.put .a (remove (s.entries .a)) with queue := s.queue.erase .a }, result)
  | .reopen => (s, "reopened")

def traceSteps (input : AdmissionTrace) : List Json := Id.run do
  let mut s : Admissions := {}
  let mut rows := #[]
  for op in input.ops do
    let (next, result) := admissionStep input.sameId s op
    s := next
    let keys := [Key.a, .b]
    rows := rows.push <| Json.mkObj [("result", toJson result), ("preparing", toJson (s.preparing.map Key.label)),
      ("queue", toJson (s.queue.map Key.label)), ("insertions", toJson (keys.map fun k => (s.entries k).insertions)),
      ("claims", toJson (keys.map fun k => (s.entries k).claims))]
  return rows.toList

/-- Browser retry checkpoints. The first RPC is admitted and claimed, but its
response is dropped. The model barrier orders a genuine tool effect relative
to a second RPC with the same request ID. -/
inductive BrowserOp | dropReceipt | retry | releaseTool
  deriving FromJson

def browserSteps (ops : List BrowserOp) : List Json := Id.run do
  let mut s : Entry := {}
  let mut receipts := #[]
  let mut lost := false
  let mut rows := #[]
  for op in ops do
    match op with
    | .dropReceipt =>
      let (accepted, receipt) := admit s true
      s := claim accepted
      receipts := receipts.push (decide (receipt = .accepted))
      lost := true
    | .retry =>
      let (accepted, receipt) := admit s true
      s := accepted
      receipts := receipts.push (decide (receipt = .accepted))
    | .releaseTool => s := execute s
    rows := rows.push <| Json.mkObj [("receipts", toJson receipts), ("lost", toJson lost),
      ("insertions", toJson s.insertions), ("messages", toJson s.claims),
      ("successfulResults", toJson s.executions), ("fileExecutions", toJson s.executions)]
  return rows.toList

/-- The two preparations overlap. The first model turn is blocked while the
second RPC finishes, then all admitted entries are claimed and executed. -/
def concurrentWeb (scenario : Scenario) : List Json := Id.run do
  let blank : Entry := {}
  let row := fun (receipts : List Bool) (entries : List Entry) =>
    Json.mkObj [("receipts",toJson receipts),("insertions",toJson (entries.map Entry.insertions)),
      ("messages",toJson (entries.map Entry.claims)),("effects",toJson ((entries.map Entry.executions).sum))]
  let distinct := decide (scenario = .distinct)
  let entries := fun a b => if distinct then [a,b] else [a]
  if scenario = .invalidAttachment then
    let (a,r) := admit blank false
    return [row [decide (r = .accepted)] [a], row [false] [execute (claim a)]]
  let a := claim (admit blank true).1
  let b := (admit (if distinct then blank else a) true).1
  return [row [] (entries blank blank),row [true] (entries a blank),
    row [true,true] (entries (if distinct then a else b) b),
    row [true,true] (entries (execute a) (execute (claim b)))]

end Unit13
