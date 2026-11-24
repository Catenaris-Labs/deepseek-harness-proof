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

end Model
