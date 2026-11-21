import Lean.Data.Json

open Lean

namespace Unit9

inductive Call | a | b
  deriving DecidableEq, FromJson

def Call.other : Call → Call
  | .a => .b
  | .b => .a

inductive Status | idle | pending | allowed | rejected | executed
  deriving DecidableEq

structure State where
  online : Bool := true
  status : Call → Status := fun _ => .idle

def State.update (s : State) (call : Call) (next : Status) : State :=
  { s with status := fun current => if current = call then next else s.status current }

def ask (s : State) (call : Call) : State :=
  if s.status call = .idle then s.update call .pending else s

def actionable (s : State) (call : Call) : Prop := s.online = true ∧ s.status call = .pending

instance (s : State) (call : Call) : Decidable (actionable s call) := by
  unfold actionable
  infer_instance

def answer (s : State) (call : Call) (allow : Bool) : State :=
  if actionable s call then s.update call (if allow then .allowed else .rejected) else s

def dispatch (s : State) (call : Call) : State :=
  if s.status call = .allowed then s.update call .executed else s

def disconnect (s : State) : State := { s with online := false }
def reconnect (s : State) : State := { s with online := true }

theorem answer_is_local (s : State) (selected other : Call) (allow : Bool) (different : other ≠ selected) :
    (answer s selected allow).status other = s.status other := by
  unfold answer
  split <;> simp [State.update, different]

theorem offline_cannot_decide (s : State) (call : Call) (allow : Bool) :
    answer (disconnect s) call allow = disconnect s := by
  simp [answer, actionable, disconnect]

theorem reconnect_preserves_every_request (s : State) :
    (reconnect (disconnect s)).status = s.status := rfl

theorem pending_request_actionable_again (s : State) (call : Call) (pending : s.status call = .pending) :
    actionable (reconnect (disconnect s)) call := by
  simp [actionable, reconnect, disconnect, pending]

theorem no_new_execution_without_approval (s : State) (call : Call)
    (before : s.status call ≠ .executed) (ran : (dispatch s call).status call = .executed) :
    s.status call = .allowed := by
  by_cases allowed : s.status call = .allowed
  · exact allowed
  · exact False.elim (before (by simpa [dispatch, allowed] using ran))

theorem approval_can_progress (s : State) (call : Call) (ready : actionable s call) :
    (dispatch (answer s call true) call).status call = .executed := by
  simp [dispatch, answer, ready, State.update]

theorem settled_cannot_be_answered_twice (s : State) (call : Call) (allow : Bool)
    (settled : s.status call ≠ .pending) : answer s call allow = s := by
  simp [answer, actionable, settled]

/-- A composer may show one member of the queue at a time. A stable online
checkpoint with a pending request must offer a reply for a real pending call. -/
def visibleFits (s : State) : List Call → Bool
  | [] => ![Call.a, .b].any (fun call => decide (actionable s call))
  | calls => decide calls.Nodup && calls.all (fun call => decide (actionable s call))

theorem pending_cannot_be_hidden (s : State) (call : Call) (ready : actionable s call) :
    visibleFits s [] = false := by
  cases call <;> simp [visibleFits, ready]

theorem shown_request_is_actionable (s : State) (visible : List Call) (call : Call)
    (fits : visibleFits s visible = true) (shown : call ∈ visible) : actionable s call := by
  cases visible with
  | nil => simp at shown
  | cons head tail =>
    simp only [visibleFits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at fits
    exact fits.2 call shown

structure CallObservation where
  asks : Nat
  decisions : List String
  ran : Bool
  deriving DecidableEq, FromJson

def observe : Status → CallObservation
  | .idle => ⟨0, [], false⟩
  | .pending => ⟨1, [], false⟩
  | .allowed => ⟨1, ["allowed-once"], false⟩
  | .rejected => ⟨1, ["rejected"], false⟩
  | .executed => ⟨1, ["allowed-once"], true⟩

structure Snapshot where
  a : CallObservation
  b : CallObservation
  visible : List Call
  deriving FromJson

def agrees (s : State) (out : Snapshot) : Bool :=
  decide (out.a = observe (s.status .a) ∧ out.b = observe (s.status .b)) && visibleFits s out.visible

structure Input where
  parallel : Bool
  reconnects : Bool
  first : Call
  secondAllowed : Bool
  deriving FromJson

structure Output where
  first : Snapshot
  second : Snapshot
  final : Snapshot
  deriving FromJson

def judge (i : Input) (out : Output) : Option String :=
  let first := ask {} .a
  let waiting := if i.parallel then ask first .b else first
  let ready := if i.reconnects then reconnect (disconnect waiting) else waiting
  if !agrees ready out.first then some "initial requests, effects or actionable composer do not match"
  else if !out.first.visible.contains i.first then some "answered request was not visible"
  else
    let after := dispatch (answer ready i.first true) i.first
    let remaining := if i.parallel then after else ask after .b
    let done := dispatch (answer remaining i.first.other i.secondAllowed) i.first.other
    if !agrees remaining out.second then some "the first decision affected an unrelated call or failed to run its own"
    else if !out.second.visible.contains i.first.other then some "the remaining request was not actionable"
    else if !agrees done out.final then some "the final audit, filesystem effects or composer do not match"
    else none

end Unit9
