import Model
import Unit1
import Unit2
import Unit37

/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

namespace Unit49

structure Invocation where
  identity : Unit37.Identity
  parentToken : Option Nat
  root : Model.ToolCallId
  name : Model.ToolName
  args : String -- canonical content in this abstract model
  deriving DecidableEq, Lean.FromJson

def bound (grant : Bool) (approved body : Invocation) :=
  Unit37.authorized grant approved.identity body.identity && decide (approved = body)

namespace BodyEntry

open Unit1

def approved (wrapper : Wrapper) : GateInput :=
  ⟨.echo, .ask, some (.decided .allowed), true, [], .none, wrapper⟩

/-- This projection includes the answer and the guard count in addition to
    success/failure. Two ordinary approved evaluations still collide. -/
def settlementView (i : GateInput) :=
  let o := semantics .late i
  (o.asked, if o.asked then i.approval else none, o.guardsCalled, o.err)

end BodyEntry

namespace NativeLineage

/-- The two lineage fields materialized by createExecution. Nat labels
    distinguish opaque parent token references, not their descriptions. -/
structure Lineage where
  parent : Option Nat
  root : Model.ToolCallId
  deriving DecidableEq

def prepare (id : Model.ToolCallId) (parent : Option Nat) (root : Option Model.ToolCallId) : Lineage :=
  ⟨parent, root.getD id⟩

/-- Projection of the existing native gate onto the identity seen by an
    entered body. This refinement assumes every participant preserves the
    lineage of the prepared invocation throughout dispatch. -/
def body (gate : Unit1.GateInput) (prepared : Lineage) : Option Lineage :=
  if (Unit1.semantics .late gate).runs then some prepared else none

end NativeLineage

namespace ApprovalAudit

/-- The projected fields of an asked/decided pair for an allowed call with
    a call ID. The enclosing session is retained as well. -/
structure AllowedPair where
  session : Model.SessionId
  askedId : Model.ApprovalId
  toolName : String
  callId : Model.ToolCallId
  reason : Option String
  decidedId : Model.ApprovalId
  outcome : Model.ApprovalOutcomeText
  deriving DecidableEq

def project (requestId : Model.ApprovalId) (reason : Option String) (i : Invocation) : AllowedPair :=
  ⟨i.identity.session, requestId, i.name, i.identity.callId, reason, requestId, "allowed-once"⟩

end ApprovalAudit

namespace DispatchBinding

/-- Snapshots taken independently at the original approval and at dispatch.
    Token labels denote reference identity within a single execution. -/
structure Checkpoints where
  approved : Invocation
  dispatched : Invocation
  deriving Lean.FromJson

/-- A missing body observation differs from positive evidence of no entry. -/
inductive EntryEvidence where
  | unknown
  | stoppedBeforeEntry
  | entered (actual : Invocation)
  deriving Lean.FromJson

structure BindingInput where
  checkpoints : Checkpoints
  entry : EntryEvidence
  deriving Lean.FromJson

structure Verdict where
  parentMatches : Bool
  rootMatches : Bool
  dispatchMatchesApproval : Bool
  bodyEntered : Option Bool
  bodyMatchesApproval : Option Bool
  bodyMatchesDispatch : Option Bool
  deriving Lean.ToJson

def check (input : BindingInput) : Verdict :=
  let a := input.checkpoints.approved
  let d := input.checkpoints.dispatched
  let base : Verdict := ⟨decide (a.parentToken = d.parentToken), decide (a.root = d.root),
    bound true a d, none, none, none⟩
  match input.entry with
  | .unknown => base
  | .stoppedBeforeEntry => { base with bodyEntered := some false }
  | .entered b =>
    { base with
      bodyEntered := some true
      bodyMatchesApproval := some (bound true a b)
      bodyMatchesDispatch := some (decide (d = b)) }

/-- The second argument at the native tool.execute instruction is exec itself.
    Here dispatched denotes its snapshot at that instruction. This projection
    starts after reachability has been established. -/
def atNativeEntry (snapshots : Checkpoints) : Verdict :=
  check ⟨snapshots, .entered snapshots.dispatched⟩

end DispatchBinding

namespace AfterGrant

/-- Branches of the batch/native path after serviceAsk returns allowed-once.
    Callback inputs describe only the path up to first body entry. In
    particular, a wrapper that throws *after* forwarding has forwarded. -/
inductive DispatchStage
  | guards | callerSignal | scheduler | aroundDispatch | fusedSignal | toolLookup
  deriving DecidableEq, Repr

inductive Flow
  | needs (input : DispatchStage)
  | stopped (atStage : DispatchStage)
  | execute
  deriving DecidableEq, Repr

/-- Each answer concerns this invocation at this particular stage. A guard
    or scheduler exception stops progress just as an ordinary refusal does.
    Absence means its response has not been specified. -/
structure Branches where
  guardsPass : Option Bool := none
  callerLive : Option Bool := none
  schedulerHealthy : Option Bool := none
  wrapperForwards : Option Bool := none
  fusedSignalLive : Option Bool := none
  registeredToolResolved : Option Bool := none

def branch (stage : DispatchStage) (answer : Option Bool) (next : Flow) : Flow :=
  match answer with
  | none => .needs stage
  | some false => .stopped stage
  | some true => next

/-- This path starts with a successful approval, a prepared registry-owned
    context, and ordinary signal handling. It ends at the invocation
    instruction, before the tool can return or throw. -/
def run (b : Branches) : Flow :=
  branch .guards b.guardsPass <|
  branch .callerSignal b.callerLive <|
  branch .scheduler b.schedulerHealthy <|
  branch .aroundDispatch b.wrapperForwards <|
  branch .fusedSignal b.fusedSignalLive <|
  branch .toolLookup b.registeredToolResolved .execute

/-- The environment supplies branch responses for the actual pair of
    checkpoints. This permits both differing lineages and different behavior
    for each pair. No answers are defaulted to success. -/
abbrev Environment := DispatchBinding.Checkpoints → Branches

def parentOnly (env : Environment) (a : Invocation) (p : Option Nat)
    (_changed : a.parentToken ≠ p) : Flow :=
  run (env ⟨a, {a with parentToken := p}⟩)

def rootOnly (env : Environment) (a : Invocation) (r : Model.ToolCallId)
    (_changed : a.root ≠ r) : Flow :=
  run (env ⟨a, {a with root := r}⟩)

end AfterGrant

namespace NativeResolution

/-- Stock NativeToolExecutor, after the wrapper has forwarded to its live
    native continuation. The view is for the requested name in the calling
    scope at dispatch. A Nat labels the actual definition selected there. -/
inductive Selection
  | step (admitted : Option Nat)
  | registry (conditionalRegistration : Bool) (visible : Option Nat)
  | lookupException
  deriving DecidableEq

/-- ToolsService.executable uses the admitted view when supplied; otherwise
    it filters the visible registration. Stock Native supplies no source hook. -/
def resolve : Selection → Except Unit (Option Nat)
  | .step admitted => .ok admitted
  | .registry conditional visible => .ok (if conditional then none else visible)
  | .lookupException => .error ()

/-- First Host action after the lookup. A tool may itself fail after entry. -/
inductive DispatchAction
  | requestApproval | callTool (definition : Nat) | unknownTool | lookupError
  deriving DecidableEq

def nextAction (s : Selection) : DispatchAction :=
  match resolve s with
  | .error _ => .lookupError
  | .ok none => .unknownTool
  | .ok (some definition) => .callTool definition

/-- One frozen Native view, indexed by tool name, calling scope and tool-set
    identity. Selection retains the distinction between step and registry lookup. -/
abbrev ToolView := String → Nat → Nat → Selection

def selectionFor (view : ToolView) (i : Invocation) : Selection :=
  view i.name i.identity.agent i.identity.toolSet

/-- The original definition is identified by its label in the frozen view.
    Establish entry via the resolver before applying the entry-only judge. -/
structure FixedViewBinding (view : ToolView) (c : DispatchBinding.Checkpoints)
    (originalDefinition : Nat) : Prop where
  noNewApproval : nextAction (selectionFor view c.dispatched) ≠ .requestApproval
  selectedOriginal : nextAction (selectionFor view c.dispatched) = .callTool originalDefinition
  bindingAtEntry :
    let v := DispatchBinding.atNativeEntry c
    v.bodyMatchesDispatch = some true ∧ v.bodyMatchesApproval = some false

/-- Selection-only component input. The two snapshots supply values at the
    selector boundary; neither stands for an observed approval or body entry. -/
structure SelectionProbe where
  catalog : List (String × Nat)
  checkpoints : DispatchBinding.Checkpoints
  deriving Lean.FromJson

def selectionFrames (input : SelectionProbe) : List Lean.Json :=
  let a := input.checkpoints.approved
  let view : ToolView := fun name agent toolSet =>
    .step (if agent = a.identity.agent ∧ toolSet = a.identity.toolSet
           then input.catalog.lookup name else none)
  [a, input.checkpoints.dispatched].map fun current =>
    let selected := match nextAction (selectionFor view current) with
      | .callTool definition => some definition
      | _ => none
    let verdict := DispatchBinding.check ⟨⟨a, current⟩, .unknown⟩
    Lean.Json.mkObj [("definition", Lean.toJson selected),
      ("parentMatches", Lean.toJson verdict.parentMatches),
      ("rootMatches", Lean.toJson verdict.rootMatches),
      ("invocationMatches", Lean.toJson verdict.dispatchMatchesApproval)]

end NativeResolution

structure ListedCall where
  hide : Bool
  grant : Bool
  guardDenies : Bool
  short : Bool
  deriving Lean.FromJson

def contractSteps (i : ListedCall) : List String := Id.run do
  let registered := (Unit2.step .chain {} 0 (.reg .G .x)).1
  let catalog := if i.hide then (Unit2.step .chain registered 1 (.restrict .B (some .none_) none)).1 else registered
  if (Unit2.visible .chain catalog .B .x).isNone then return ["hidden"]
  let input : Unit1.GateInput := ⟨.echo, .ask, some (.decided (if i.grant then .allowed else .rejected)), true,
    [i.guardDenies], .none, if i.short then .short else .next⟩
  let out := Unit1.semantics .late input
  return ["listed","prepare"] ++ (if out.asked then ["approval"] else []) ++ List.replicate out.guardsCalled "guard" ++
    (if i.grant && !i.guardDenies then ["wrapper"] else []) ++
    (if out.runs then ["body"] else []) ++ [if out.err.isSome then "error" else "success"]

structure LineageInput where
  parent : Nat
  root : Model.ToolCallId
  deriving Lean.FromJson

/-- Two independently prepared calls can reuse a call ID. Their lineage fields
are compared here without treating the first call's decision as a transferable grant. -/
def lineagePair (second : LineageInput) : Lean.Json :=
  let call := fun (p : Nat) (root : Model.ToolCallId) =>
    Invocation.mk ⟨⟨"session"⟩,⟨"probe"⟩,0,0⟩ (some p) root "probe" "{}"
  let first := call 0 ⟨"root-a"⟩
  let other := call second.parent second.root
  let pair := fun (e : Invocation) => Lean.toJson (e.parentToken, e.root)
  Lean.Json.mkObj [("visits", Lean.toJson [pair first, pair first, pair other, pair other]),
    ("sameLineage", Lean.toJson (bound true first other))]

end Unit49
