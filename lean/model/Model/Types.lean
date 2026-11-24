import Model.Core

namespace Model

/-- When the harness resolves an unknown tool, relative to its policy hooks. -/
inductive LookupTiming | strict | late deriving DecidableEq, Repr

/-- A service can be unavailable even though the SDK models only answered requests. -/
inductive ApprovalOutcome | decided (reply : ReplyDecision) | unavailable
  deriving DecidableEq, Repr

inductive SessionPrincipal (subject : Type) | owner | viewer (id : subject)
  deriving DecidableEq

structure SocketEndpoint (addressType : Type) where
  address : addressType
  port : Nat
  deriving DecidableEq, Lean.FromJson

structure JobOutput (statusType : Type) where
  status : statusType
  output : List String := []
  deriving DecidableEq

/-- Reference IDs are allocated within one turn in the TypeScript observation. -/
structure ToolExecutionIdentity where
  session : SessionId
  callId : ToolCallId
  agent : Nat
  toolSet : Nat
  deriving DecidableEq, Lean.FromJson, Lean.ToJson

structure ToolVisit (stageType identityType : Type) where
  stage : stageType
  identity : identityType
  deriving DecidableEq, Lean.FromJson, Lean.ToJson

/-- Unit fixtures retain their JSON field names for the same session identity. -/
def decodeInvocationKey (sessionField : String) (j : Lean.Json) : Except String InvocationKey := do
  return ⟨← j.getObjValAs? SessionId sessionField, ← j.getObjValAs? ToolCallId "callId"⟩

structure ApprovalPair (observation : Type) where
  a : observation
  b : observation
  deriving Lean.FromJson, Lean.ToJson

/-- Common fields of the Native, PTC and side-lookup result envelopes. -/
structure ToolResultStatus where
  isError : ToolResultFailed
  code : Option ToolErrorCode
  deriving Lean.FromJson, Repr

structure ToolAudit (keyType : Type) where
  key : keyType
  failed : ToolResultFailed
  code : Option ToolErrorCode
  values : List String
  deriving DecidableEq, Lean.FromJson

structure ReviewCallResult where
  executed : Bool
  isError : ToolResultFailed
  errorCode : Option ToolErrorCode
  deriving DecidableEq, Lean.FromJson

/-- Each Web review fixture names the slots it accepts and supplies its own
    additional events. Logs keep the original flat strings, such as "allowB". -/
inductive ReviewWebStep (slot extra : Type)
  | start (atSlot : slot)
  | allow (atSlot : slot)
  | other (op : extra)

def decodeReviewStep [Lean.FromJson extra] (slots : List (String × slot)) (j : Lean.Json) :
    Except String (ReviewWebStep slot extra) := do
  let some op := j.getTag? | throw "no inductive tag found"
  for (name, atSlot) in slots do
    if op == "call" ++ name then return .start atSlot
    if op == "allow" ++ name then return .allow atSlot
  return .other (← Lean.fromJson? j)

def reviewSlotsABC : List (String × Fin 3) := [("A", 0), ("B", 1), ("C", 2)]

inductive RepairAction (call result : Type)
  | dispatch (c : call)
  | appendResult (r : result)
  deriving DecidableEq

end Model
