import Model
import Lean.Data.Json


/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Unit5

inductive Placement | sameSession | differentSessions | sameCallId
  deriving FromJson

inductive ReplyCommand | approve | deny | cancel
  deriving DecidableEq

abbrev SdkDecision := Option Model.ReplyDecision

inductive Plan | approveThenCancel | denyThenCancel | cancelThenApprove | cancelThenDeny
  deriving FromJson

def Plan.event (plan : Plan) (second : Bool) : ReplyCommand :=
  match plan, second with
  | .approveThenCancel, false | .cancelThenApprove, true => .approve
  | .denyThenCancel, false | .cancelThenDeny, true => .deny
  | _, _ => .cancel

inductive ReplySchedule | aabb | abab | abba | baab | baba | bbaa
  deriving FromJson

def ReplySchedule.events : ReplySchedule → List (Model.ApprovalSlot × Bool) :=
  let a₁ := (Model.ApprovalSlot.a, false)
  let a₂ := (Model.ApprovalSlot.a, true)
  let b₁ := (Model.ApprovalSlot.b, false)
  let b₂ := (Model.ApprovalSlot.b, true)
  fun
    | .aabb => [a₁, a₂, b₁, b₂]
    | .abab => [a₁, b₁, a₂, b₂]
    | .abba => [a₁, b₁, b₂, a₂]
    | .baab => [b₁, a₁, a₂, b₂]
    | .baba => [b₁, a₁, b₂, a₂]
    | .bbaa => [b₁, b₂, a₁, a₂]

structure SdkApprovalInput where
  placement : Placement
  first : Model.ApprovalSlot
  planA : Plan
  planB : Plan
  schedule : ReplySchedule
  deriving FromJson

abbrev PendingApprovals := Model.ApprovalSlot → SdkDecision

def advance (status : SdkDecision) (event : ReplyCommand) : SdkDecision :=
  match status, event with
  | none, .approve => some .allowed
  | none, .deny => some .rejected
  | none, .cancel => some .cancelled
  | some decision, _ => some decision

def step (s : PendingApprovals) (action : Model.ApprovalSlot × ReplyCommand) : PendingApprovals :=  -- A1 A2
  fun slot => if slot = action.1 then advance (s slot) action.2 else s slot

def replay (s : PendingApprovals) : List (Model.ApprovalSlot × ReplyCommand) → List PendingApprovals
  | [] => [s]
  | action :: rest => s :: replay (step s action) rest

structure SdkRequest extends Model.InvocationKey where
  toolName : String := "echo"
  deriving ToJson

def request (placement : Placement) : Model.ApprovalSlot → SdkRequest
  | .a => ⟨⟨⟨"session-a"⟩, ⟨"call-a"⟩⟩, "echo"⟩
  | .b => match placement with
    | .sameSession => ⟨⟨⟨"session-a"⟩, ⟨"call-b"⟩⟩, "echo"⟩
    | .differentSessions => ⟨⟨⟨"session-b"⟩, ⟨"call-b"⟩⟩, "echo"⟩
    | .sameCallId => ⟨⟨⟨"session-b"⟩, ⟨"call-a"⟩⟩, "echo"⟩

structure Execution extends Model.InvocationKey where
  marker : String
  deriving ToJson

structure SdkApprovalObservation where
  outcomes : List String
  result : String
  deriving ToJson

def observeCall : SdkDecision → SdkApprovalObservation  -- A3
  | none => ⟨[], "pending"⟩
  | some .allowed => ⟨["allowed-once"], "ok"⟩
  | some .rejected => ⟨["rejected"], "APPROVAL_REJECTED"⟩
  | some .cancelled => ⟨["cancelled"], "ABORTED_BEFORE_DISPATCH"⟩

structure SdkSnapshot extends Model.ApprovalPair SdkApprovalObservation where
  executions : List Execution
  deriving ToJson

def marker : Model.ApprovalSlot → String
  | .a => "a"
  | .b => "b"

def snapshot (placement : Placement) (s : PendingApprovals) : SdkSnapshot :=
  let executions := [Model.ApprovalSlot.a, Model.ApprovalSlot.b].filterMap fun slot =>
    if s slot = some .allowed then
      let req := request placement slot
      some { sessionId := req.sessionId, callId := req.callId, marker := marker slot }
    else none
  ⟨⟨observeCall (s .a), observeCall (s .b)⟩, executions⟩

structure SdkApprovalOutput where
  requests : List SdkRequest
  asks : List SdkRequest
  steps : List SdkSnapshot
  deriving ToJson

def semantics (i : SdkApprovalInput) : SdkApprovalOutput :=
  let req := request i.placement
  let start := match i.first with
    | .a => [req .a, req .b]
    | .b => [req .b, req .a]
  let actions := i.schedule.events.map fun (slot, second) =>
    let plan := match slot with
      | .a => i.planA
      | .b => i.planB
    (slot, plan.event second)
  ⟨start, [req .a, req .b], (replay (fun _ => none) actions).map (snapshot i.placement)⟩

def replyEvent : Model.ReplyDecision → ReplyCommand
  | .allowed => .approve
  | .rejected => .deny
  | .cancelled => .cancel

end Unit5
