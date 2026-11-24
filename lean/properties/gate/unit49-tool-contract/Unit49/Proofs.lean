import Unit49.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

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

theorem native_entry_after_change (a d : Invocation)
    (changed : a.parentToken ≠ d.parentToken ∨ a.root ≠ d.root) :
    let v := atNativeEntry ⟨a, d⟩
    v.bodyMatchesDispatch = some true ∧ v.bodyMatchesApproval = some false := by
  constructor
  · simp [atNativeEntry, check]
  · exact entered_with_changed_field a d d (changed.imp (⟨·, rfl⟩) (⟨·, rfl⟩))

end DispatchBinding

namespace AfterGrant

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

end NativeResolution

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
