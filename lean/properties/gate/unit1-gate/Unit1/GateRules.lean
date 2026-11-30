import Unit1.Model

namespace Unit1.GateRules

structure Answer where
  runs : Bool
  asked : Bool
  guardsCalled : Nat
  isError : Bool
  code : Option String
  name : Option String
  deniedBy : Option Nat
  deriving Lean.FromJson

private def failedAs (o : Answer) (kind code : String) : Bool :=
  o.isError && o.name == some kind && o.code == some code

private def canAsk (i : GateInput) : Bool :=
  i.pre == .ask && i.hasAgent && i.approval.isSome && i.abort != .entry && i.abort != .pre

private def approved (i : GateInput) : Bool :=
  canAsk i && i.abort != .approval && i.approval == some (.decided .allowed)

private def clearedPolicy (i : GateInput) : Bool :=
  i.abort != .entry && (i.pre == .next || i.pre == .allow || approved i)

/-- R2 R3. The fixture's explicit denial carries its own error identity. -/
def policy (i : GateInput) (o : Answer) : Bool :=
  (i.abort == .entry || i.pre != .deny || (!o.runs && failedAs o "PolicyDenied" "POLICY_DENIED")) &&
  (i.abort == .entry || i.pre != .cancel || (!o.runs && failedAs o "AbortError" "ABORTED_BEFORE_DISPATCH"))

/-- R4 R4a R4b R4c R8e. Cancellation inside the responder withdraws the request.
The fixture's proposed reply and the service's effective decision are distinct. -/
def approval (i : GateInput) (o : Answer) : Bool := Id.run do
  if o.asked != canAsk i then return false
  if i.pre != .ask || i.abort == .entry then return true
  if !i.hasAgent || i.approval.isNone then
    return !o.runs && failedAs o "ApprovalError" "APPROVAL_UNAVAILABLE"
  if i.abort == .approval || i.abort == .pre then
    return !o.runs && failedAs o "AbortError" "ABORTED_BEFORE_DISPATCH"
  match i.approval with
  | some (.decided .rejected) => return !o.runs && failedAs o "ApprovalError" "APPROVAL_REJECTED"
  | some (.decided .cancelled) => return !o.runs && failedAs o "ApprovalError" "APPROVAL_CANCELLED"
  | some .unavailable => return !o.runs && failedAs o "ApprovalError" "APPROVAL_UNAVAILABLE"
  | _ => return true

/-- R1 R5 R5a R5b R5c R8d. The first denying guard fixes the stopping index. -/
def guards (i : GateInput) (o : Answer) : Bool := Id.run do
  if !clearedPolicy i then return o.guardsCalled == 0 && o.deniedBy.isNone
  let prefixSize := (i.guards.takeWhile (!·)).length
  if prefixSize == i.guards.length then return o.guardsCalled == prefixSize && o.deniedBy.isNone
  return o.guardsCalled == prefixSize + 1 && o.deniedBy == some prefixSize &&
    !o.runs && o.isError && o.code.isNone && o.name.isNone

/-- R6 R7 R8a–d. Check the actual effect separately from the reported error. -/
def execution (i : GateInput) (o : Answer) : Bool := Id.run do
  let entered := clearedPolicy i && !(i.guards.contains true) && i.tool == .echo &&
    i.wrapper == .next && i.abort != .pre && i.abort != .wrapper
  if o.runs != entered then return false
  if i.abort == .entry then return failedAs o "AbortError" "ABORTED_BEFORE_DISPATCH"
  if !clearedPolicy i || i.guards.contains true then return true
  if entered then
    return if i.abort == .body || i.abort == .after then failedAs o "AbortError" "ABORTED"
           else !o.isError && o.code.isNone && o.name.isNone
  if i.abort == .pre || (i.abort == .wrapper && i.wrapper == .next) then
    return failedAs o "AbortError" "ABORTED_BEFORE_DISPATCH"
  if i.tool == .ghost then
    -- R7 leaves the precedence of a short-circuiting wrapper open. The body
    -- still cannot run. Only the late semantic model predicts that exact error.
    return i.wrapper == .short || failedAs o "ToolNotFoundError" "UNKNOWN_TOOL"
  if i.abort == .wrapper || i.abort == .after then return failedAs o "AbortError" "ABORTED_BEFORE_DISPATCH"
  return !o.isError && o.code.isNone && o.name.isNone

def Spec (i : GateInput) (o : Answer) : Prop :=
  policy i o && approval i o && guards i o && execution i o

instance (i : GateInput) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

structure WithDecision extends Answer where
  effectiveApproval : Option String
  deriving Lean.FromJson

/-- Q2 concerns the service's effective refusal, not the responder's proposed
reply. R8e supplies a separate, observable premise check at this entry point. -/
def q2 (denialFirst : Bool) (i : GateInput) (o : WithDecision) : Bool := Id.run do
  if i.abort != .approval || !o.asked then return true
  if o.effectiveApproval == some "rejected" then
    return if denialFirst then failedAs o.toAnswer "ApprovalError" "APPROVAL_REJECTED"
           else failedAs o.toAnswer "AbortError" "ABORTED_BEFORE_DISPATCH"
  return o.effectiveApproval == some "cancelled" && !o.runs

end Unit1.GateRules
