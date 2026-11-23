import Model.Core

namespace Model

/-- Finite invocation scope: the keys denote already pending calls, with no key reuse
    inside this lifecycle. The queue is seeded at the start of the observation. -/
structure SystemState (α : Type) where
  decisions : InvocationKey → Option ReplyDecision
  waiting : List α × List α
  children : InvocationKey → ChildPhase

def initialSystem (step turn : List α) : SystemState α :=
  ⟨approvals.init, (step, turn), fun _ => .running⟩

inductive SystemEvent
  | answer (reply : AnswerEvent)
  | claim (atTurn : Bool)
  | stop (key : InvocationKey)
  | finish (key : InvocationKey) (value : String)

def stopChild : ChildPhase → ChildPhase
  | .running => .stopping
  | other => other

def system (initial : SystemState α) : Smh.Machine (SystemState α) SystemEvent where
  init := initial
  step s
    | .answer e => { s with decisions := approvals.step s.decisions e }
    | .claim b => { s with waiting := (inboxClaims (α := α) [] []).step s.waiting b }
    | .stop k => { s with
        decisions := approvals.step s.decisions ⟨k, .cancelled, []⟩
        children := putAt s.children k (stopChild (s.children k)) }
    | .finish k v => { s with children := putAt s.children k (finishChild v (s.children k)) }

/-- Retrying stop is idempotent for the whole state, including other keys and the inbox. -/
theorem stop_twice (s : SystemState α) (k : InvocationKey) :
    (system s).run [.stop k, .stop k] = (system s).run [.stop k] := by
  cases s with
  | mk decisions waiting children =>
    simp only [Smh.Machine.run, Smh.Machine.runFrom, List.foldl_cons, List.foldl_nil, system]
    congr 1
    · funext j
      by_cases h : j = k <;> simp [approvals, h]
    · funext j
      by_cases h : j = k
      · subst j
        simp [putAt]
        cases children k <;> rfl
      · simp [putAt, h]

/-- Stopping a settled child with a recorded decision leaves the state intact. -/
theorem stop_after_settlement (s : SystemState α) (k : InvocationKey) (d : ReplyDecision)
    (decided : s.decisions k = some d)
    (closed : s.children k = .aborted ∨ ∃ v, s.children k = .completed v) :
    (system s).step s (.stop k) = s := by
  cases s with
  | mk decisions waiting children =>
    change decisions k = some d at decided
    change children k = .aborted ∨ ∃ v, children k = .completed v at closed
    simp only [system]
    congr 1
    · funext j
      by_cases h : j = k <;> simp [approvals, h, decided]
    · funext j
      by_cases h : j = k
      · subst j
        rcases closed with hc | ⟨v, hc⟩ <;> simp [putAt, stopChild, hc]
      · simp [putAt, h]

def approvalProjection (step turn : List α) : Smh.Refinement
    (system (initialSystem step turn)) approvals where
  state := SystemState.decisions
  event
    | .answer e => some e
    | .stop k => some ⟨k, .cancelled, []⟩
    | _ => none
  init := rfl
  step s e := by cases e <;> rfl

def queueProjection (step turn : List α) : Smh.Refinement
    (system (initialSystem step turn)) (inboxClaims step turn) where
  state := SystemState.waiting
  event
    | .claim b => some b
    | _ => none
  init := rfl
  step s e := by cases e <;> rfl

/-- Joint observation of one approval and its child's result. -/
structure ChildView where
  decision : Option ReplyDecision
  phase : ChildPhase

inductive ChildEvent | reply (d : ReplyDecision) | stop | finish (v : String)

def childLifecycle (initial : ChildView) : Smh.Machine ChildView ChildEvent where
  init := initial
  step s
    | .reply d => { s with decision := s.decision.or (some d) }
    | .stop => ⟨s.decision.or (some .cancelled), stopChild s.phase⟩
    | .finish v => { s with phase := finishChild v s.phase }

def childView (s : SystemState α) (k : InvocationKey) : ChildView := ⟨s.decisions k, s.children k⟩

def childProjection (initial : SystemState α) (k : InvocationKey) : Smh.Refinement
    (system initial) (childLifecycle (childView initial k)) where
  state s := childView s k
  event
    | .answer e => if k = e.key then some (.reply e.decision) else none
    | .claim _ => none
    | .stop key => if k = key then some .stop else none
    | .finish key v => if k = key then some (.finish v) else none
  init := rfl
  step s e := by
    cases e with
    | claim => rfl
    | answer e => by_cases h : k = e.key <;> simp [h, system, childView, approvals, childLifecycle]
    | stop key => by_cases h : k = key <;> simp [h, system, childView, approvals, putAt, childLifecycle]
    | finish key v => by_cases h : k = key <;> simp [h, system, childView, putAt, childLifecycle]

def ChildView.cancelled (s : ChildView) : Prop :=
  s.decision = some .cancelled ∧ (s.phase = .stopping ∨ s.phase = .aborted)

private theorem cancelled_suffix (initial : ChildView) (events : List ChildEvent) (s : ChildView)
    (h : s.cancelled) : ((childLifecycle initial).runFrom s events).cancelled := by
  induction events generalizing s with
  | nil => exact h
  | cons e rest ih =>
    apply ih
    obtain ⟨d, hp | hp⟩ := h <;> cases e <;>
      simp [ChildView.cancelled, childLifecycle, stopChild, finishChild, d, hp]

/-- Once a pending running child is stopped, any later replies, results, sibling
    activity and inbox claims preserve cancellation and exclude successful completion. -/
theorem stopped_child_rejects_late_results (before : SystemState α) (k : InvocationKey)
    (pending : before.decisions k = none) (running : before.children k = .running)
    (suffix : List SystemEvent) :
    let stopped := (system before).step before (.stop k)
    (childView ((system stopped).run suffix) k).cancelled := by
  let stopped := (system before).step before (.stop k)
  have start : (childView stopped k).cancelled := by
    simp [stopped, ChildView.cancelled, childView, system, approvals, putAt, stopChild, pending, running]
  apply (childProjection stopped k).invariant ChildView.cancelled _ ⟨suffix, rfl⟩
  rintro _ ⟨events, rfl⟩
  exact cancelled_suffix _ events _ start

end Model
