import «PtyExitProgram.types»
import SystemdScope

namespace HarnessSecurity.PtyExit
open ProcessExit (Outcome)

structure Member where
  pid : Nat
  started : String
  deriving Repr, DecidableEq

structure Snapshot where
  tree : List Member
  session : List Member
  alive : List Member
  deriving Repr, DecidableEq

def verified (pid : Nat) (captured : Option String) (s : Snapshot) :=
  let current := s.tree.find? (fun m => m.pid == pid)
  Pure.ptyAdopt captured.isSome current.isSome (current.map Member.started |>.getD "") (captured.getD "")

def descendants (pid : Nat) (captured : Option String) (old : List Member) (s : Snapshot) :=
  let newMembers := if verified pid captured s then s.tree ++ s.session else []
  (old ++ newMembers).eraseDups.filter fun m => m.pid != pid && s.alive.contains m

theorem descendant_origin (pid : Nat) (captured : Option String) (scans : List Snapshot)
    (m : Member) (h : m ∈ scans.foldl (descendants pid captured) []) :
    ∃ s ∈ scans, verified pid captured s = true ∧ (m ∈ s.tree ∨ m ∈ s.session) := by
  suffices ∀ old : List Member, m ∈ scans.foldl (descendants pid captured) old →
      m ∈ old ∨ ∃ s ∈ scans, verified pid captured s = true ∧ (m ∈ s.tree ∨ m ∈ s.session) by
    simpa using this [] h
  clear h
  induction scans with
  | nil => exact fun _ mem => Or.inl mem
  | cons s ss ih =>
    intro old mem
    rcases ih _ mem with found | ⟨w, hw, hv, hm⟩
    · by_cases v : verified pid captured s = true
      · simp [descendants, v] at found
        rcases found.1 with held | fromTree | fromSession
        · exact Or.inl held
        · exact Or.inr ⟨s, by simp, v, Or.inl fromTree⟩
        · exact Or.inr ⟨s, by simp, v, Or.inr fromSession⟩
      · left; exact (by simpa [descendants, v] using found : m ∈ old ∧ _).1
    · exact Or.inr ⟨w, by simp [hw], hv, hm⟩

/-- One final inspection in stopDescendants, including the previous wait's survivors. -/
def lastScan (pid : Nat) (root : Option String) (tracked waited : List Member) (s : Snapshot) :=
  (waited ++ descendants pid root tracked s).eraseDups.filter (fun m => s.alive.contains m)

inductive First where
  | waiting | stopped | failed | timeout
  deriving Repr, DecidableEq

inductive WaitResult where
  | waiting | stopped | firstError | finalError | bothErrors
  deriving Repr, DecidableEq

def First.label : First → String
  | .waiting => "pending" | .stopped => "stopped" | .failed => "failed" | .timeout => "timeout"

/-- After a timeout 'later' is the original observation. After an early
    rejection it is a fresh wait made after escalation. -/
def ownerWait (first : First) (later : Outcome) : WaitResult :=
  if first == .waiting then .waiting else
  match Pure.ptyOwnerNext first.label, later with
  | "stopped", _ => .stopped
  | _, .pending => .waiting
  | "fresh", .ok => .firstError
  | "fresh", .error => .bothErrors
  | _, .error => .finalError
  | _, .ok => .stopped

theorem owner_confirmation (first : First) (later : Outcome) :
    ownerWait first later = .stopped ↔ first = .stopped ∨ (first = .timeout ∧ later = .ok) := by
  cases first <;> cases later <;> decide

theorem failed_then_fresh_success : ownerWait .failed .ok = .firstError := rfl

def join (first next : Outcome) : Outcome := if first == .ok then next else first

theorem join_ok (a b : Outcome) : join a b = .ok ↔ a = .ok ∧ b = .ok := by
  cases a <;> cases b <;> decide

inductive Scan where
  | waiting | fault | observed (survivors : List Member)
  deriving Repr, DecidableEq

def scanGate : Scan → Outcome
  | .waiting => .pending
  | .fault => .error
  | .observed xs => if Pure.ptyHasSurvivors xs.length then .error else .ok

theorem scan_ok (s : Scan) : scanGate s = .ok ↔ s = .observed [] := by
  cases s with
  | waiting | fault => decide
  | observed xs => cases xs <;> simp [scanGate, Pure.ptyHasSurvivors]

inductive Backend where
  | managed (termSent : Outcome) (first : First) (escalation later directRace : Outcome) (exited : Bool)
  | fallback (before after : Scan) (shellOperations : Outcome) (windows exited captured alive : Bool)
  deriving Repr, DecidableEq

def rangeGate (w : WaitResult) : Outcome :=
  match w with | .waiting => .pending | .stopped => .ok | _ => .error

def escalate (first : First) (operation : Outcome) : Outcome :=
  if first == .timeout || first == .failed then operation else .ok

/-- 'directRace' includes a rejected direct result if awaited; if top-level
    exit is already recorded the source skips that wait and its gate is ok. -/
def physical : Backend → Outcome
  | .managed term first kill later race exited =>
    join term (join (escalate first kill) (join (rangeGate (ownerWait first later))
      (join race (if exited then .ok else .error))))
  | .fallback before after operations windows exited captured alive =>
    let gone := if windows then Pure.ptyObservedShellGone exited captured alive else exited
    join (scanGate before) (join operations (join (if gone then .ok else .error) (scanGate after)))

def corroborated : Backend → Prop
  | .managed term first kill later race exited =>
    term = .ok ∧ (first = .stopped ∨ (first = .timeout ∧ kill = .ok ∧ later = .ok)) ∧ race = .ok ∧ exited = true
  | .fallback before after operations windows exited captured alive =>
    before = .observed [] ∧ after = .observed [] ∧ operations = .ok ∧
      (exited = true ∨ (windows = true ∧ captured = true ∧ alive = false))

theorem backend_receipt (b : Backend) : physical b = .ok ↔ corroborated b := by
  cases b with
  | managed term first kill later race exited =>
    cases first <;> cases later <;> cases exited <;>
      simp [physical, corroborated, join_ok, rangeGate, ownerWait, escalate, First.label, Pure.ptyOwnerNext]
  | fallback before after ops windows exited captured alive =>
    cases windows <;> cases exited <;> cases captured <;> cases alive <;>
      simp [physical, corroborated, join_ok, scan_ok, Pure.ptyObservedShellGone, and_left_comm, and_comm]

theorem synthetic_exit_origin (before after : Scan) (ops : Outcome)
    (windows exited captured alive finalExit finalAlive : Bool)
    (observed : physical (.fallback before after ops windows exited captured alive) = .ok)
    (monotone : exited = true → finalExit = true)
    (synthetic : Pure.ptySyntheticExit windows finalExit captured finalAlive = true) :
    windows = true ∧ captured = true ∧ alive = false ∧ finalAlive = false ∧ finalExit = false := by
  have h := (backend_receipt _).mp observed
  cases windows <;> cases finalExit <;> cases captured <;>
    simp_all [corroborated, Pure.ptySyntheticExit]

theorem fallback_last_scans (pid : Nat) (root : Option String)
    (tracked₁ waited₁ tracked₂ waited₂ : List Member) (s₁ s₂ : Snapshot)
    (ops : Outcome) (windows exited captured alive : Bool)
    (ok : physical (.fallback (.observed (lastScan pid root tracked₁ waited₁ s₁))
        (.observed (lastScan pid root tracked₂ waited₂ s₂)) ops windows exited captured alive) = .ok) :
    (∀ m ∈ waited₁ ++ descendants pid root tracked₁ s₁, m ∉ s₁.alive) ∧
    (∀ m ∈ waited₂ ++ descendants pid root tracked₂ s₂, m ∉ s₂.alive) := by
  have h := (backend_receipt _).mp ok
  simp only [corroborated, Scan.observed.injEq] at h
  constructor
  · simpa [lastScan, List.filter_eq_nil_iff] using h.1
  · simpa [lastScan, List.filter_eq_nil_iff] using h.2.1

inductive Direct where
  | waiting | failed | exited (code : Option Int)
  deriving Repr, DecidableEq

def topResult (code : Int) (signalMissing signalZero : Bool) : Direct :=
  .exited (if Pure.ptyKeepsExitCode signalMissing signalZero then some code else none)

def display (drain : Outcome) (result : Direct) : Direct :=
  match drain with | .pending => .waiting | .error => .failed | .ok => result

theorem displayed_exit (drain : Outcome) (result : Direct) (code : Option Int) :
    display drain result = .exited code ↔ drain = .ok ∧ result = .exited code := by
  cases drain <;> simp [display]

structure Attempt where
  backend : Backend
  disposables : Outcome  -- data/exit listener disposal and final local cleanup work in closeOnce
  activity : Outcome     -- dispose shell activity before the stock registry callback
  deriving Repr, DecidableEq

def teardown (a : Attempt) := join (physical a.backend) a.disposables
def receipt (a : Attempt) := join (teardown a) a.activity

inductive Phase where
  | available | cleaning | removed
  deriving Repr, DecidableEq

inductive Event where
  | topExit | terminate | hostExit | attempt (a : Attempt)
  deriving Repr, DecidableEq

def step (monitor : Bool) (s : Phase) : Event → Phase
  | .topExit => if Pure.ptyRetainOnExit monitor || s != .available then s else .cleaning
  | .terminate => if s == .available then .cleaning else s
  | .hostExit => s
  | .attempt a => if s != .cleaning then s else
    match receipt a with | .pending => .cleaning | .error => .available | .ok => .removed

/-- Pending and failed attempts can be interleaved with repeated explicit
    termination requests and host-exit notifications. -/
theorem removal_requires_teardown (monitor : Bool) (events : List Event)
    (removed : (events.foldl (step monitor) .available) = .removed) :
    ∃ a, Event.attempt a ∈ events ∧ corroborated a.backend ∧ a.disposables = .ok ∧ a.activity = .ok := by
  suffices ∀ s : Phase, events.foldl (step monitor) s = .removed → s = .removed ∨
      ∃ a, Event.attempt a ∈ events ∧ corroborated a.backend ∧ a.disposables = .ok ∧ a.activity = .ok by
    simpa using this .available removed
  clear removed
  induction events with
  | nil => exact fun _ h => Or.inl h
  | cons e es ih =>
    intro s h
    rcases ih _ h with hs | ⟨a, mem, evidence⟩
    · by_cases already : s = .removed
      · exact Or.inl already
      · right
        cases e with
        | attempt a =>
          have accepted : receipt a = .ok := by
            cases s <;> cases hr : receipt a <;> simp_all [step]
          exact ⟨a, by simp, by simpa [receipt, teardown, join_ok, backend_receipt, and_assoc] using accepted⟩
        | topExit => cases s <;> cases monitor <;> simp_all [step, Pure.ptyRetainOnExit]
        | terminate | hostExit => cases s <;> simp_all [step]
    · exact Or.inr ⟨a, by simp [mem], evidence⟩

theorem monitored_top_exit_retained : step true .available .topExit = .available := rfl

/-- The Web terminal's closeProcess promise also waits for final output
    consumption and the controller release. A failed capture can finish the
    drain by publishing a failed display state. -/
def webClose (a : Attempt) (drained release followers screenDispose : Outcome) :=
  join (receipt a) (join drained (join release (join followers screenDispose)))

theorem web_close_evidence (a : Attempt) (drained release followers screenDispose : Outcome) :
    webClose a drained release followers screenDispose = .ok ↔ corroborated a.backend ∧
    a.disposables = .ok ∧ a.activity = .ok ∧ drained = .ok ∧ release = .ok ∧ followers = .ok ∧ screenDispose = .ok := by
  simp [webClose, receipt, teardown, join_ok, backend_receipt, and_assoc]

/-- One systemd observation, starting with the remembered establishment fact.
    A stop already cached by an owner can use its original observation here. -/
def scopeOutcome : List (Bool × SystemdScope.Input) → Outcome
  | [] => .pending
  | (s, .read p f) :: tail =>
    let action := SystemdScope.decision s (p.read f)
    if action.stops then .ok else if action == .error then .error else scopeOutcome tail
  | _ :: tail => scopeOutcome tail

theorem scope_stop_witness (entries : List (Bool × SystemdScope.Input)) (ok : scopeOutcome entries = .ok) :
    ∃ s p f, (s, SystemdScope.Input.read p f) ∈ entries ∧ SystemdScope.evidence s (p.read f) = true := by
  induction entries with
  | nil => cases ok
  | cons x xs ih =>
    obtain ⟨s, i⟩ := x
    cases i with
    | read p f =>
      by_cases stop : (SystemdScope.decision s (p.read f)).stops = true
      · exact ⟨s, p, f, by simp, (SystemdScope.stop_iff_manager_evidence s _).mp stop⟩
      · have tail : scopeOutcome xs = .ok := by
          simp [scopeOutcome, stop] at ok
          split at ok <;> simp_all
        obtain ⟨a, b, c, hm, he⟩ := ih tail
        exact ⟨a, b, c, by simp [hm], he⟩
    | host _ | signalCheck _ =>
      obtain ⟨a, b, c, hm, he⟩ := ih ok
      exact ⟨a, b, c, by simp [hm], he⟩

def scopeFirst (timeout : Bool) (original : Outcome) : First :=
  if timeout then .timeout else match original with
  | .pending => .waiting | .error => .failed | .ok => .stopped

theorem managed_terminal_scope_receipt (history : List SystemdScope.Input) (established timeout : Bool)
    (term kill race fresh : Outcome) (exited : Bool)
    (h : let entries := SystemdScope.annotate established history
     let original := scopeOutcome entries
     physical (.managed term (scopeFirst timeout original) kill (if timeout then original else fresh) race exited) = .ok) :
    exited = true ∧ ∃ s p f, (s, SystemdScope.Input.read p f) ∈ SystemdScope.annotate established history ∧
      SystemdScope.evidence s (p.read f) = true := by
  dsimp only at h
  have facts := (backend_receipt _).mp h
  have result : scopeOutcome (SystemdScope.annotate established history) = .ok ∧ exited = true := by
    cases hr : scopeOutcome (SystemdScope.annotate established history) <;> cases timeout <;>
      simp_all [corroborated, scopeFirst]
  exact ⟨result.2, scope_stop_witness _ result.1⟩

end HarnessSecurity.PtyExit
