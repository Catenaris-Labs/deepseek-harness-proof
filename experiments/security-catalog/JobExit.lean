import «JobExitProgram.types»
import ProcessExit

namespace HarnessSecurity.JobExit
open ProcessExit

theorem same_native_job (job processHandle : Int) :
    Pure.jobAssignedHandle job processHandle = job ∧
    Pure.jobCountedHandle job processHandle = job ∧ Pure.jobClosedHandle job processHandle = job := by
  exact ⟨rfl, rfl, rfl⟩

inductive ParentEvent where
  | spawn | processError | target | startError | malformed | cleanExit | badExit | disconnect | startSendFailure | terminateAckFailure | terminateThrow
  deriving DecidableEq, Repr

structure Facts where
  spawned : Bool := false
  exit : Option Bool := none
  message : Bool := false
  disconnected : Bool := false
  deriving DecidableEq, Repr

def observe (f : Facts) : ParentEvent → Facts
  | .spawn => { f with spawned := true }
  | .target | .startError => { f with message := true }
  | .cleanExit => { f with exit := some true }
  | .badExit => { f with exit := some false }
  | .disconnect => { f with disconnected := true }
  | _ => f

inductive Verdict where
  | pending | failed | neverSpawned | clean
  deriving DecidableEq, Repr

def check (f : Facts) : Verdict :=
  match Pure.jobParentGate f.spawned f.exit.isSome (f.exit.getD false) f.message f.disconnected with
  | "ok" => .clean
  | "error" => .failed
  | _ => .pending

def assess (f : Facts) (e : ParentEvent) : Verdict :=
  match e with
  | .processError => if f.spawned then .failed else .neverSpawned
  | .malformed | .startSendFailure | .terminateThrow => .failed
  | .terminateAckFailure => if f.message then .pending else .failed
  | .spawn => .pending
  | .target | .startError => if f.message then .failed else check (observe f e)
  | .cleanExit | .badExit | .disconnect => check (observe f e)

theorem clean_gate (f : Facts) :
    check f = .clean ↔ f.spawned = true ∧ f.exit = some true ∧ f.message = true := by
  obtain ⟨spawn, ex, msg, disc⟩ := f
  cases ex with
  | none => cases spawn <;> decide +revert
  | some code => cases code <;> cases spawn <;> cases msg <;> decide +revert

private theorem check_never_spawned (f : Facts) : check f ≠ .neverSpawned := by
  unfold check
  split <;> decide

structure Parent where
  facts : Facts := {}
  direct : Outcome := .pending
  range : Outcome := .pending
  deriving DecidableEq, Repr

/-- First promise settlement wins, including when direct and range have
    different outcomes. Events are delivered callbacks (Node once semantics). -/
def settle (old next : Outcome) := if old == .pending then next else old

def parentStep (s : Parent) (e : ParentEvent) : Parent := Id.run do
  let v := assess s.facts e
  let range := match v with
    | .pending => Outcome.pending
    | .clean | .neverSpawned => .ok
    | .failed => .error
  let direct := if (e == .target || e == .startError) && !s.facts.message then
      (if e == .target then Outcome.ok else .error)
    else if v == .failed || e == .processError then .error else .pending
  return ⟨observe s.facts e, settle s.direct direct, settle s.range range⟩

def directEvent (before after : Outcome) : List Event :=
  if before != .pending then [] else
  match after with
  | .ok => [.directOK] | .error => [.directError] | .pending => []

def rangeEvent (before after : Outcome) : List Event :=
  if before != .pending then [] else
  match after with
  | .ok => [.ownerOK] | .error => [.ownerError] | .pending => []

def callbacks (s : Parent) (e : ParentEvent) : List Event :=
  let n := parentStep s e
  directEvent s.direct n.direct ++ rangeEvent s.range n.range

def journal : Parent → List ParentEvent → List (Parent × ParentEvent)
  | _, [] => []
  | s, e :: rest => (s, e) :: journal (parentStep s e) rest

def accepted (s : Parent) (e : ParentEvent) : Prop :=
  (e = .processError ∧ s.facts.spawned = false) ∨
    ((observe s.facts e).spawned = true ∧ (observe s.facts e).exit = some true ∧
      (observe s.facts e).message = true ∧ assess s.facts e = .clean)

private theorem accept_step (s : Parent) (e : ParentEvent) (h : Event.ownerOK ∈ callbacks s e) :
    accepted s e := by
  have d : Event.ownerOK ∉ directEvent s.direct (parentStep s e).direct := by
    cases s.direct <;> cases (parentStep s e).direct <;> decide
  have r := (List.mem_append.mp h).resolve_left d
  have result : assess s.facts e = .clean ∨ assess s.facts e = .neverSpawned := by
    cases hr : s.range <;> cases hv : assess s.facts e <;>
      simp_all [rangeEvent, parentStep, settle]
  unfold accepted
  rcases result with clean | never
  · right
    have ready : check (observe s.facts e) = .clean := by
      cases e <;> simp_all [assess] <;> split_ifs at clean <;> simp_all
    exact ⟨(clean_gate _).mp ready |>.1, (clean_gate _).mp ready |>.2.1, (clean_gate _).mp ready |>.2.2, clean⟩
  · left
    cases e <;> simp_all [assess, check_never_spawned] <;> split_ifs at never <;> simp_all [check_never_spawned]

def registryEvents (s : Parent) (es : List ParentEvent) : List Event :=
  (journal s es).flatMap (fun (p, e) => callbacks p e)

theorem removed_has_runner_receipt (s : Parent) (es : List ParentEvent)
    (h : (run false {} (registryEvents s es)).release = .removed) :
    ∃ p e, (p, e) ∈ journal s es ∧ accepted p e := by
  obtain ⟨⟨p, e⟩, mem, ok⟩ := List.mem_flatMap.mp (removal_has_owner_callback false _ h)
  exact ⟨p, e, mem, accept_step p e ok⟩

theorem rejected_range_stays_rejected (s : Parent) (es : List ParentEvent) (h : s.range = .error) :
    (es.foldl parentStep s).range = .error := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (by simp [parentStep, settle, h])

inductive Send where
  | idle | target | failure | deliveredTarget | deliveredFailure
  deriving DecidableEq, Repr

def Send.delivered (s : Send) := s == .deliveredTarget || s == .deliveredFailure

/-- Lifecycle after start() has acquired the native Job and process handles.
    Failed queries/close attempts provide no successful accounting sample.
    Explicit failure completion is the runner's synchronous release/finish. -/
inductive RunnerEvent where
  | targetExit | reportFailure | ack | account (active : Nat) (closeSucceeded : Bool)
  | noSample | finishFailure
  deriving DecidableEq, Repr

structure Runner where
  send : Send := .idle
  emptyClosed : Bool := false
  status : Outcome := .pending
  deriving DecidableEq, Repr

def observedZero : RunnerEvent → Bool
  | .account n closed => Pure.jobEmptyCount (Int.ofNat n) && closed
  | _ => false

def runnerStep (s : Runner) (e : RunnerEvent) : Runner := Id.run do
  if s.status != .pending then
    -- A send that began before finish can still acknowledge delivery.
    if e == .ack then
      match s.send with
      | .target => return { s with send := .deliveredTarget }
      | .failure => return { s with send := .deliveredFailure }
      | _ => return s
    return s
  match e with
  | .targetExit => return if s.send == .idle then { s with send := .target } else s
  | .reportFailure => return if s.send == .idle then { s with send := .failure } else s
  | .finishFailure => return { s with status := .error }
  | .noSample => return s
  | .account _ _ =>
    if s.emptyClosed || !observedZero e then return s
    return { s with emptyClosed := true, status := if Pure.finishOnJobClose s.send.delivered then .ok else .pending }
  | .ack =>
    match s.send with
    | .target => return { s with
        send := .deliveredTarget
        status := if Pure.finishOnDelivery s.emptyClosed then .ok else .pending }
    | .failure => return { s with send := .deliveredFailure }
    | _ => return s

theorem late_target_ack_preserves_failure (closed : Bool) :
    runnerStep ⟨.target, closed, .error⟩ .ack = ⟨.deliveredTarget, closed, .error⟩ := by rfl

private theorem runner_invariant (s : Runner) (e : RunnerEvent)
    (h : s.status = .ok → s.emptyClosed = true ∧ s.send.delivered = true) :
    (runnerStep s e).status = .ok → (runnerStep s e).emptyClosed = true ∧ (runnerStep s e).send.delivered = true := by
  obtain ⟨snd, empty, status⟩ := s
  cases status <;> cases e <;> cases snd <;> cases empty <;>
    simp_all [runnerStep, Send.delivered, Pure.finishOnDelivery, Pure.finishOnJobClose] <;> split_ifs <;> simp_all

private theorem closed_has_sample (s : Runner) (es : List RunnerEvent)
    (closed : (es.foldl runnerStep s).emptyClosed = true) :
    s.emptyClosed = true ∨ ∃ e ∈ es, observedZero e = true := by
  induction es generalizing s with
  | nil => exact Or.inl closed
  | cons e es ih =>
    rcases ih _ closed with hs | ⟨w, hw, obs⟩
    · by_cases old : s.emptyClosed = true
      · exact Or.inl old
      · right; refine ⟨e, by simp, ?_⟩
        obtain ⟨snd, empty, status⟩ := s
        cases status <;> cases e <;> cases snd <;>
          simp_all [runnerStep, Pure.finishOnDelivery, Pure.finishOnJobClose] <;> split_ifs at * <;> simp_all
    · exact Or.inr ⟨w, by simp [hw], obs⟩

theorem acquired_job_clean_exit (es : List RunnerEvent) (done_ : (es.foldl runnerStep {}).status = .ok) :
    (es.foldl runnerStep {}).send.delivered = true ∧ .account 0 true ∈ es := by
  have inv : ∀ s : Runner, (s.status = .ok → s.emptyClosed = true ∧ s.send.delivered = true) →
      (es.foldl runnerStep s).status = .ok →
      (es.foldl runnerStep s).emptyClosed = true ∧ (es.foldl runnerStep s).send.delivered = true := by
    clear done_
    induction es with
    | nil => exact fun _ h => h
    | cons e rest ih => exact fun s h => ih _ (runner_invariant s e h)
  obtain ⟨he, hd⟩ := inv {} (by decide) done_
  obtain h | ⟨e, mem, z⟩ := closed_has_sample {} es he
  · cases h
  · refine ⟨hd, ?_⟩
    cases e <;> simp_all [observedZero, Pure.jobEmptyCount]

private theorem no_clean_callback (s : Parent) (es : List ParentEvent) (spawned : s.facts.spawned = true)
    (old : s.facts.exit ≠ some true) (none_ : ParentEvent.cleanExit ∉ es) :
    ∀ p e, (p, e) ∈ journal s es → ¬accepted p e := by
  induction es generalizing s with
  | nil => simp [journal]
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at none_
    have hs : (observe s.facts x).spawned = true := by cases x <;> simp [observe, spawned]
    have hx : (observe s.facts x).exit ≠ some true := by cases x <;> simp_all [observe]
    intro p e hp
    rcases List.mem_cons.mp hp with eq | mem
    · cases eq
      simp [accepted, spawned, hx]
    · exact ih _ hs hx none_.2 _ _ mem

inductive Wire where
  | runner (e : RunnerEvent)
  | parent (e : ParentEvent)
  deriving DecidableEq, Repr

def parentPart (es : List Wire) := es.filterMap fun
  | .parent e => some e
  | .runner _ => none

def runnerPart (es : List Wire) := es.filterMap fun
  | .runner e => some e
  | .parent _ => none

private theorem locate_exit (es : List Wire) (h : ParentEvent.cleanExit ∈ parentPart es) :
    ∃ before after, es = before ++ .parent .cleanExit :: after := by
  induction es with
  | nil => simp [parentPart] at h
  | cons w ws ih =>
    by_cases hit : w = .parent .cleanExit
    · exact ⟨[], ws, by simp [hit]⟩
    · have later : ParentEvent.cleanExit ∈ parentPart ws := by
        cases w with
        | runner e => exact h
        | parent e => simpa [parentPart, Ne.symm (show e ≠ .cleanExit by simpa using hit)] using h
      obtain ⟨pre, post, eq⟩ := ih later
      exact ⟨w :: pre, post, by simp [eq]⟩

/-- Start after this native runner has spawned and acquired its Job. The
    host must report this same runner's normal exit status. No constraint
    on relative ordering of private IPC and exit notifications is needed. -/
theorem acquired_removal_has_zero_accounting (es : List Wire)
    (sameRunner : ∀ before after, es = before ++ .parent .cleanExit :: after →
      ((runnerPart before).foldl runnerStep {}).status = .ok)
    (removed : (run false {} (registryEvents { facts := { spawned := true } } (parentPart es))).release = .removed) :
    ∃ before after, es = before ++ .parent .cleanExit :: after ∧
      .account 0 true ∈ runnerPart before ∧ ((runnerPart before).foldl runnerStep {}).send.delivered = true := by
  obtain ⟨p, e, mem, accepted_⟩ := removed_has_runner_receipt _ _ removed
  have clean : ParentEvent.cleanExit ∈ parentPart es := by
    apply Classical.byContradiction
    intro none_
    exact no_clean_callback { facts := { spawned := true } } _ rfl (by decide) none_ p e mem accepted_
  obtain ⟨before, after, eq⟩ := locate_exit es clean
  obtain ⟨delivered, empty⟩ := acquired_job_clean_exit _ (sameRunner before after eq)
  exact ⟨before, after, eq, empty, delivered⟩


end HarnessSecurity.JobExit
