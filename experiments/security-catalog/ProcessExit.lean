import «ProcessExitProgram.types»

namespace HarnessSecurity.ProcessExit

inductive Observer where
  | idle | pending | failed | confirmed
  deriving DecidableEq, Repr

/-- Status of the promise chain installed by LocalSubprocessService.spawn. -/
inductive Release where
  | directPending | subscribed | rejected | removed
  deriving DecidableEq, Repr

structure State where
  observer : Observer := .idle
  release : Release := .directPending
  terminating : Bool := false
  timer : Bool := false
  deriving DecidableEq, Repr

inductive Event where
  | wait | terminate | grace | directOK | directError | ownerOK | ownerError
  deriving DecidableEq, Repr

def confirmed (s : State) := s.observer == .confirmed

def observe (s : State) : State :=
  if s.observer == .idle then { s with observer := .pending } else s

def startTermination (s : State) : State :=
  if Pure.terminationStopped (confirmed s) s.terminating then s
  else { observe s with terminating := true, timer := true }

/-- Both branches of done.then(release, release) subscribe after direct settlement. -/
def directSettled (s : State) : State :=
  if s.release != .directPending then s else
  let release := match s.observer with
    | .confirmed => Release.removed
    | .failed => .rejected
    | _ => .subscribed
  { observe s with release }

/-- One event includes its promise reactions up to quiescence.
    Owner callbacks refer to the current pending observation. -/
def step (cleanup : Bool) (s : State) : Event → State
  | .wait => observe s
  | .terminate => startTermination s
  | .grace => { s with timer := false }
  | .directOK => directSettled s
  | .directError => if s.release == .directPending then directSettled (startTermination s) else s
  | .ownerOK =>
    if s.observer != .pending then s else
    { s with
      observer := .confirmed
      timer := false
      release := if s.release == .subscribed then .removed else s.release }
  | .ownerError =>
    if s.observer != .pending then s else
    { s with
      observer := if Pure.retryExit (s.release != .directPending) cleanup then .idle else .failed
      release := if s.release == .subscribed then .rejected else s.release }

def run (cleanup : Bool) (s : State) (events : List Event) : State :=
  events.foldl (step cleanup) s

/-- Signals requested by ordinary termination and its timer. The separate
    emergency host-exit operation has its own contract. -/
def signal (s : State) : Event → Option String
  | .terminate => if Pure.terminationStopped (confirmed s) s.terminating then none else some "SIGTERM"
  | .directError => if s.release != .directPending then none else signalOnFailure
  | .grace => if s.timer && !Pure.signalStopped (confirmed s) then some "SIGKILL" else none
  | _ => none
where
  signalOnFailure := if Pure.terminationStopped (confirmed s) s.terminating then none else some "SIGTERM"

def ordinarySignals (cleanup : Bool) (s : State) : List Event → List String
  | [] => []
  | e :: es => (signal s e).toList ++ ordinarySignals cleanup (step cleanup s e) es

/-- Observable result at entry for a caller with a pre-aborted wait bound. -/
def preAbortedWait (s : State) := Pure.immediateExit (confirmed s)

private theorem registration_step (cleanup : Bool) (s : State) (e : Event)
    (h : s.release = .removed → s.observer = .confirmed) :
    (step cleanup s e).release = .removed → (step cleanup s e).observer = .confirmed := by
  obtain ⟨o, r, t, g⟩ := s
  cases e <;> cases o <;> cases r <;> cases t <;>
    simp_all [step, directSettled, observe, startTermination, confirmed, Pure.terminationStopped]

theorem removal_requires_confirmation (cleanup : Bool) (events : List Event) :
    (run cleanup {} events).release = .removed → (run cleanup {} events).observer = .confirmed := by
  suffices ∀ s : State, (s.release = .removed → s.observer = .confirmed) →
      (run cleanup s events).release = .removed → (run cleanup s events).observer = .confirmed by
    exact this {} (by decide)
  induction events with
  | nil => exact fun _ h => h
  | cons e es ih => exact fun s h => ih _ (registration_step cleanup s e h)

private theorem without_callback (cleanup : Bool) (events : List Event) (s : State) (hs : s.observer ≠ .confirmed)
    (h : Event.ownerOK ∉ events) : (run cleanup s events).observer ≠ .confirmed := by
  induction events generalizing s with
  | nil => exact hs
  | cons e es ih =>
    simp only [List.mem_cons, not_or] at h
    apply ih _ _ h.2
    obtain ⟨o, r, t, g⟩ := s
    cases e <;> cases o <;> cases r <;> cases t <;>
      simp_all [step, directSettled, observe, startTermination, confirmed, Pure.terminationStopped, Pure.retryExit] <;> cases cleanup <;> decide

theorem removal_has_owner_callback (cleanup : Bool) (events : List Event)
    (removed : (run cleanup {} events).release = .removed) : Event.ownerOK ∈ events := by
  apply Classical.byContradiction
  intro missing
  exact without_callback cleanup events {} (by decide) missing (removal_requires_confirmation _ _ removed)

/-- Quantifies over traces, so repeatedly waiting, observing exit, or asking
    for termination cannot substitute for a direct result. -/
theorem direct_pending_without_result (cleanup : Bool) (events : List Event) (s : State)
    (pending : s.release = .directPending) (ok : Event.directOK ∉ events)
    (err : Event.directError ∉ events) : (run cleanup s events).release = .directPending := by
  induction events generalizing s with
  | nil => exact pending
  | cons e es ih =>
    simp only [List.mem_cons, not_or] at ok err
    apply ih _ _ ok.2 err.2
    obtain ⟨o, r, t, g⟩ := s
    cases pending
    cases e <;> cases o <;> cases t <;>
      simp_all [step, observe, startTermination, confirmed, Pure.terminationStopped]

private theorem confirmation_step (cleanup : Bool) (s : State) (e : Event) (h : s.observer = .confirmed) :
    (step cleanup s e).observer = .confirmed ∧ signal s e = none := by
  obtain ⟨o, r, t, g⟩ := s
  cases h
  cases e <;> cases r <;> simp [step, observe, startTermination, directSettled, signal,
    signal.signalOnFailure, confirmed, Pure.terminationStopped, Pure.signalStopped]

theorem confirmed_range_stays_quiet (cleanup : Bool) (s : State) (events : List Event)
    (h : s.observer = .confirmed) :
    (run cleanup s events).observer = .confirmed ∧ ordinarySignals cleanup s events = [] := by
  induction events generalizing s with
  | nil => exact ⟨h, rfl⟩
  | cons e es ih =>
    obtain ⟨hc, hs⟩ := confirmation_step cleanup s e h
    obtain ⟨hc', hs'⟩ := ih _ hc
    exact ⟨hc', by simp [ordinarySignals, hs, hs']⟩

theorem preaborted_receipt_iff_confirmed (s : State) :
    preAbortedWait s = true ↔ s.observer = .confirmed := by simp [preAbortedWait, confirmed, Pure.immediateExit]

theorem failed_observer_retained (s : State) (pending : s.observer = .pending)
    (settled : s.release ≠ .directPending) :
    (step true s .ownerError).observer = .failed := by simp [step, Pure.retryExit, pending, settled]

theorem direct_result_alone (cleanup : Bool) :
    (run cleanup {} [.directOK]).release = .subscribed ∧
    (run cleanup {} [.directError]).release = .subscribed := by decide +revert

/-- Results of the two independent inputs to the ordinary disposal join.
    A direct rejection is caught before Promise.all; a range rejection propagates. -/
inductive Outcome where
  | pending | ok | error
  deriving DecidableEq, Repr

def disposeOne (direct range : Outcome) : Outcome :=
  match range, direct with
  | .error, _ => .error
  | .ok, .ok | .ok, .error => .ok
  | _, _ => .pending

theorem disposal_receipt (direct range : Outcome) :
    disposeOne direct range = .ok ↔ direct ≠ .pending ∧ range = .ok := by
  cases direct <;> cases range <;> decide

theorem unreadable_range_fails_even_before_direct :
    disposeOne .pending .error = .error := rfl

theorem all_ordinary_disposals (handles : List (Outcome × Outcome)) :
    handles.all (fun (d, r) => disposeOne d r == .ok) = true ↔
    ∀ h ∈ handles, h.1 ≠ .pending ∧ h.2 = .ok := by
  simp [List.all_eq_true, disposal_receipt]

end HarnessSecurity.ProcessExit
