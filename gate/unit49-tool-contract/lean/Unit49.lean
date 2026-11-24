import Model
import Unit1
import Unit2
import Unit37
namespace Unit49

/-- The pinned Native path resolves an unknown name at dispatch. -/
theorem ghost_no_body (i : Unit1.GateInput) (h : i.tool = .ghost) :
    (Unit1.semantics .late i).runs = false := Unit1.unknown_never_runs _ _ h

theorem ghost_can_be_asked :
    let i : Unit1.GateInput := ⟨.ghost,.ask,some (.decided .allowed),true,[],.none,.next⟩
    (Unit1.semantics .late i).asked = true ∧ (Unit1.semantics .late i).err = some .unknownTool := by decide

/-- A preset's own entry can remain visible there and disappear for its child. -/
theorem preset_boundary (s : Unit2.St) (n : Unit2.Nm) (r : Unit2.Reg)
    (a : Unit2.lookup s .A n = some r) (b : Unit2.lookup s .B n = none)
    (denied : Unit2.allAdmit s .A n = false) :
    Unit2.visible .chain s .A n = some r ∧ Unit2.visible .chain s .B n = none := by
  exact ⟨Unit2.own_wins _ _ _ _ _ a, by simp [Unit2.visible,b,denied,Unit2.guardOpt]⟩

structure Invocation where
  identity : Unit37.Identity
  parentToken : Option Nat
  root : Model.ToolCallId
  name : Model.ToolName
  args : String -- canonical content in this abstract model
  deriving DecidableEq, Lean.FromJson

def bound (grant : Bool) (approved body : Invocation) :=
  Unit37.authorized grant approved.identity body.identity && decide (approved = body)

theorem binding_requires_same_invocation (grant : Bool) (a b : Invocation) :
    bound grant a b = true ↔ grant = true ∧ a = b := by
  cases grant <;> simp [bound,Unit37.authorized,Model.boundTo] <;> grind

theorem changed_parent_requires_new_binding (a b : Invocation) (h : a.parentToken ≠ b.parentToken) :
    bound true a b = false := by
  have ne : a ≠ b := fun eq => h (congrArg Invocation.parentToken eq)
  simp [bound,ne]

theorem changed_root_requires_new_binding (a b : Invocation) (h : a.root ≠ b.root) :
    bound true a b = false := by
  have ne : a ≠ b := fun eq => h (congrArg Invocation.root eq)
  simp [bound,ne]
/-- When two candidate bodies have identical observations, those observations
cannot decide full binding to the original invocation. The projection may
include an opaque approval ID or other facts which stay fixed between them. -/
theorem observation_cannot_decide_lineage (view : Invocation → α) (original other : Invocation)
    (same : view original = view other)
    (different : original.parentToken ≠ other.parentToken ∨ original.root ≠ other.root) :
    ¬ ∃ decideBound : α → Bool, ∀ body, decideBound (view body) = bound true original body := by
  rintro ⟨decideBound, correct⟩
  have matched := (binding_requires_same_invocation true original original).mpr ⟨rfl,rfl⟩
  have mismatch : bound true original other = false := different.elim
    (changed_parent_requires_new_binding original other) (changed_root_requires_new_binding original other)
  have left := correct original
  rw [same, correct other, matched, mismatch] at left
  contradiction

namespace BodyEntry

open Unit1

/-- The normal Native gate after a real grant. "echo" means the lookup in this
    two-tool model resolved a registered body. The abort field is the phase of
    cancellation, so "body" and "after" do not preclude entry. -/
theorem granted_entry_iff (i : GateInput) (asked : (semantics .late i).asked = true)
    (grant : decision i = (.allow, true)) :
    (semantics .late i).runs = true ↔
      i.tool = .echo ∧ i.guards.any id = false ∧ i.wrapper = .next ∧ i.abort ≠ .wrapper := by
  have pastEntry : i.abort ≠ .entry := by
    intro stopped
    simp [semantics, stopped] at asked
  have pastPre : i.abort ≠ .pre := by
    intro stopped
    cases pre : i.pre <;> cases answer : i.approval <;> cases agent : i.hasAgent <;>
      simp [decision, pre, answer, agent, stopped] at grant
  simp [runs_iff, pastEntry, pastPre, grant]

private def approved (wrapper : Wrapper) : GateInput :=
  ⟨.echo, .ask, some (.decided .allowed), true, [], .none, wrapper⟩

/-- This projection includes the answer and the guard count in addition to
    success/failure. Two ordinary approved evaluations still collide. -/
def settlementView (i : GateInput) :=
  let o := semantics .late i
  (o.asked, if o.asked then i.approval else none, o.guardsCalled, o.err)

theorem approved_success_both_paths :
    settlementView (approved .next) = (true, some (.decided .allowed), 0, none) ∧
    settlementView (approved .short) = settlementView (approved .next) ∧
    (semantics .late (approved .next)).runs = true ∧
    (semantics .late (approved .short)).runs = false := by decide

theorem settlement_cannot_decide_entry :
    ¬ ∃ f : (Bool × Option Model.ApprovalOutcome × Nat × Option Err) → Bool,
      ∀ i, f (settlementView i) = (semantics .late i).runs := by
  rintro ⟨f, correct⟩
  obtain ⟨_, equalViews, entered, skipped⟩ := approved_success_both_paths
  have forward := correct (approved .next)
  have short := correct (approved .short)
  rw [equalViews, skipped] at short
  rw [entered, short] at forward
  contradiction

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

open Unit1 in
theorem approved_body_iff (gate : GateInput) (asked : (semantics .late gate).asked = true)
    (allowed : decision gate = (.allow, true)) (id : Model.ToolCallId) (parent : Option Nat)
    (root : Option Model.ToolCallId) (seen : Lineage) :
    body gate (prepare id parent root) = some seen ↔
      (gate.tool = .echo ∧ gate.guards.any _root_.id = false ∧ gate.wrapper = .next ∧
        gate.abort ≠ .wrapper) ∧ seen.parent = parent ∧ seen.root = root.getD id := by
  have entry := BodyEntry.granted_entry_iff gate asked allowed
  cases seen with
  | mk p r =>
    by_cases runs : (semantics .late gate).runs = true
    · simp [body, runs, entry.mp runs, prepare, eq_comm]
    · constructor
      · simp [body, runs]
      · intro h
        exact (runs (entry.mpr h.1)).elim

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

/-- Compare two candidate bodies against the very same recorded approval. -/
theorem parent_only (a : Invocation) (parent : Option Nat) (changed : a.parentToken ≠ parent)
    (requestId : Model.ApprovalId) (reason : Option String) :
    let b := {a with parentToken := parent}
    project requestId reason a = project requestId reason b ∧ bound true a b = false :=
  ⟨rfl, changed_parent_requires_new_binding a _ changed⟩

theorem root_only (a : Invocation) (root : Model.ToolCallId) (changed : a.root ≠ root)
    (requestId : Model.ApprovalId) (reason : Option String) :
    let b := {a with root := root}
    project requestId reason a = project requestId reason b ∧ bound true a b = false :=
  ⟨rfl, changed_root_requires_new_binding a _ changed⟩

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

theorem parent_changed (a d : Invocation) (parent : a.parentToken ≠ d.parentToken)
    (root : a.root = d.root) (entry : EntryEvidence) :
    let v := check ⟨⟨a, d⟩, entry⟩
    v.parentMatches = false ∧ v.rootMatches = true ∧ v.dispatchMatchesApproval = false := by
  cases entry <;> simp [check, parent, root, changed_parent_requires_new_binding a d parent]

theorem root_changed (a d : Invocation) (parent : a.parentToken = d.parentToken)
    (root : a.root ≠ d.root) (entry : EntryEvidence) :
    let v := check ⟨⟨a, d⟩, entry⟩
    v.parentMatches = true ∧ v.rootMatches = false ∧ v.dispatchMatchesApproval = false := by
  cases entry <;> simp [check, parent, root, changed_root_requires_new_binding a d root]

/-- The observed body need only retain the changed field, not the entire
    dispatch snapshot, for the original grant to fail full binding. -/
theorem entered_with_changed_field (a d b : Invocation)
    (changed : (a.parentToken ≠ d.parentToken ∧ b.parentToken = d.parentToken) ∨
               (a.root ≠ d.root ∧ b.root = d.root)) :
    (check ⟨⟨a, d⟩, .entered b⟩).bodyMatchesApproval = some false := by
  rcases changed with ⟨p, retained⟩ | ⟨r, retained⟩
  · exact congrArg some (changed_parent_requires_new_binding a b (retained ▸ p))
  · exact congrArg some (changed_root_requires_new_binding a b (retained ▸ r))

/-- The second argument at the native tool.execute instruction is exec itself.
    Here dispatched denotes its snapshot at that instruction. This projection
    starts after reachability has been established. -/
def atNativeEntry (snapshots : Checkpoints) : Verdict :=
  check ⟨snapshots, .entered snapshots.dispatched⟩

theorem native_entry_after_change (a d : Invocation)
    (changed : a.parentToken ≠ d.parentToken ∨ a.root ≠ d.root) :
    let v := atNativeEntry ⟨a, d⟩
    v.bodyMatchesDispatch = some true ∧ v.bodyMatchesApproval = some false := by
  constructor
  · simp [atNativeEntry, check]
  · exact entered_with_changed_field a d d (changed.imp (⟨·, rfl⟩) (⟨·, rfl⟩))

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

theorem execute_iff (b : Branches) :
    run b = .execute ↔ b.guardsPass = some true ∧ b.callerLive = some true ∧
      b.schedulerHealthy = some true ∧ b.wrapperForwards = some true ∧
      b.fusedSignalLive = some true ∧ b.registeredToolResolved = some true := by
  have pass (s : DispatchStage) (a : Option Bool) (f : Flow) :
      branch s a f = .execute ↔ a = some true ∧ f = .execute := by
    cases a with
    | none => simp [branch]
    | some v => cases v <;> simp [branch]
  simp [run, pass]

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

theorem first_unspecified_after_grant (a : Invocation) (p : Option Nat) (r : Model.ToolCallId)
    (hp : a.parentToken ≠ p) (hr : a.root ≠ r) :
    parentOnly (fun _ => {}) a p hp = .needs .guards ∧
    rootOnly (fun _ => {}) a r hr = .needs .guards := ⟨rfl, rfl⟩

theorem wrapper_short_circuit (b : Branches)
    (guards : b.guardsPass = some true) (live : b.callerLive = some true)
    (scheduled : b.schedulerHealthy = some true) (short : b.wrapperForwards = some false) :
    run b = .stopped .aroundDispatch := by
  simp [run, branch, guards, live, scheduled, short]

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

theorem resolver_does_not_request_approval (s : Selection) :
    nextAction s ≠ .requestApproval := by
  unfold nextAction
  split <;> simp

theorem enters_selected_definition_iff (s : Selection) (definition : Nat) :
    nextAction s = .callTool definition ↔ resolve s = .ok (some definition) := by
  unfold nextAction
  split <;> simp_all

/-- Specialize the earlier control-flow theorem to the suffix actually under
    consideration. Reaching the live native continuation discharges the first
    five branches, independently of whether the lookup will find a tool. -/
theorem refines_forwarded_path (s : Selection) :
    let available := (resolve s).toOption.join.isSome
    AfterGrant.run ⟨some true, some true, some true, some true, some true, some available⟩ = .execute ↔
      ∃ d, nextAction s = .callTool d := by
  unfold nextAction
  cases resolve s with
  | error => simp [Except.toOption, Option.join, AfterGrant.run, AfterGrant.branch]
  | ok v => cases v <;> simp [Except.toOption, Option.join, AfterGrant.run, AfterGrant.branch]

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

theorem fixed_view_parent_only (view : ToolView) (a : Invocation) (originalDefinition : Nat)
    (available : resolve (selectionFor view a) = .ok (some originalDefinition))
    (parent : Option Nat) (changed : a.parentToken ≠ parent) :
    FixedViewBinding view ⟨a, {a with parentToken := parent}⟩ originalDefinition := by
  refine ⟨resolver_does_not_request_approval _, (enters_selected_definition_iff _ _).2 available, ?_⟩
  exact DispatchBinding.native_entry_after_change a _ (.inl changed)

theorem fixed_view_root_only (view : ToolView) (a : Invocation) (originalDefinition : Nat)
    (available : resolve (selectionFor view a) = .ok (some originalDefinition))
    (root : Model.ToolCallId) (changed : a.root ≠ root) :
    FixedViewBinding view ⟨a, {a with root := root}⟩ originalDefinition := by
  refine ⟨resolver_does_not_request_approval _, (enters_selected_definition_iff _ _).2 available, ?_⟩
  exact DispatchBinding.native_entry_after_change a _ (.inr changed)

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

/-- Approval binding includes the complete invocation. -/
def sharedRefinement (grant : Bool) (approved : Invocation) : Smh.FnRefinement
    (Model.boundTo grant approved) (bound grant approved) where
  input := id
  output := id
  agrees := by
    intro x
    apply Bool.eq_iff_iff.mpr
    simp [Model.boundTo, binding_requires_same_invocation]

/-- Project the observed identity, parent and root at body entry for a fixed tool contract. -/
def sessionBinding (k : Model.CardOccurrence) (approved : Invocation) (grant : Bool) : Smh.Refinement
    (Model.inFlightProtocol k {} (fun i : Invocation =>
      .bodyIdentity i.identity i.parentToken i.root))
    (Model.currentValue (none : Option Bool)) where
  state s := (s.val.surfaces k).identity.map (fun (id,p,r) =>
    bound grant approved {approved with identity := id, parentToken := p, root := r})
  event i := some (some (bound grant approved {approved with
    identity := i.identity, parentToken := i.parentToken, root := i.root}))
  init := rfl
  step s e := by simp [Model.inFlightProtocol,s.property,Model.sessionStep,Model.surfaceStep,Model.putAt,Model.currentValue]

def contractGuards (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol {} (fun e => .signal k (Model.SurfaceOp.guard e))) Model.guardScan :=
  Model.surfaceProjection k _ (fun s => (s.guards.length, Unit1.firstDeny s.guards)) Model.SurfaceOp.guard (rfl) (by intro s d; simp [Model.surfaceStep,Model.guardScan,Unit1.firstDeny_snoc])

theorem sessionBindingMixed (k : Model.CardOccurrence) (approved : Invocation) (grant : Bool) :
    (Model.surfaceSlice k).Tracks (Model.whenLive k (sessionBinding k approved grant).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

theorem contractGuardsMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks ((contractGuards k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

private def sessionBindingDecoder (k : Model.CardOccurrence) (approved : Invocation) (grant : Bool) : Model.LiveDecoderFor (sessionBinding k approved grant) where
  read
    | .signal j (.bodyIdentity ident parent rootId) => if j = k then some {approved with identity := ident,parentToken := parent,root := rootId} else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; simp

def sessionBindingExecution (k : Model.CardOccurrence) (approved : Invocation) (grant : Bool) : Smh.Refinement Model.sessionMachine
    (Model.liveExecution k (Model.surfaceSlice k) (sessionBinding k approved grant) (sessionBindingDecoder k approved grant)) :=
  Model.liveExecutionProjection k (Model.surfaceSlice k) (sessionBinding k approved grant) (sessionBindingMixed k approved grant) (sessionBindingDecoder k approved grant)

def contractGuardsExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine Model.guardScan :=
  Unit1.guardsAcrossSession k

theorem sessionBindingInHost (k : Model.CardOccurrence) (approved : Invocation) (grant : Bool) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionBindingExecution k approved grant)) :=
  Model.replayInHost _

theorem contractGuardsInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (contractGuardsExecution k)) :=
  Model.replayInHost _

end Unit49
