/-
Judge for the side check: the registry changes between preparation and
execution. Only the cells the documentation decides are constrained (see
../REPORT.md); a programmatic call without a step snapshot whose definition is
replaced before dispatch is left open and only observed.
-/
import Model
import Lean.Data.Json
import Smh

open Lean

namespace Side

structure LookupInput where
  withToolSet : Bool
  change : String
  «when» : String
  deriving FromJson

structure LookupOutput extends Model.ToolResultStatus where
  ran : Option String
  renderedBy : Option String
  deriving FromJson

/-- The change happens before the body starts. -/
def beforeDispatch (i : LookupInput) : Bool := i.when != "body"

def Spec (i : LookupInput) (o : LookupOutput) : Prop :=
  -- S1: nothing changed: v1 runs and renders.
  (i.change = "none" → o.ran = some "v1" ∧ o.isError = false ∧ o.renderedBy = some "v1")
  -- S2 (SUB 182, README 71): with the step snapshot, a same-name replacement,
  -- a shadow or a disposal before dispatch stops the call.
  ∧ (i.withToolSet = true ∧ i.change ≠ "none" ∧ beforeDispatch i = true →
      o.ran = none ∧ o.code = some "UNKNOWN_TOOL")
  -- S3: a disposed tool with no replacement cannot run.
  ∧ (i.change = "remove" ∧ beforeDispatch i = true → o.ran = none ∧ o.code = some "UNKNOWN_TOOL")
  -- S4 (`get` JSDoc): a successful result is rendered by the definition that executed.
  ∧ (o.isError = false → o.renderedBy = o.ran)
  -- S5: a started body is not interrupted by a registry change.
  ∧ (beforeDispatch i = false → o.ran = some "v1" ∧ o.isError = false)

instance (i : LookupInput) (o : LookupOutput) : Decidable (Spec i o) := by unfold Spec; infer_instance

def judge (i : LookupInput) (o : LookupOutput) : Option String :=
  if Spec i o then none else some "the output violates S1-S5"

theorem judge_none_iff (i : LookupInput) (o : LookupOutput) : judge i o = none ↔ Spec i o := by
  unfold judge; split <;> simp_all

/-- Project the premise of S2 onto the shared snapshot invalidation rule. -/
def sharedRefinement : Smh.FnRefinement
    (fun p : Bool × Bool × Bool => Model.snapshotInvalidated p.1 p.2.1 p.2.2)
    (fun i => decide (i.withToolSet = true ∧ i.change ≠ "none" ∧ beforeDispatch i = true)) where
  input i := (i.withToolSet, decide (i.change ≠ "none"), decide (i.when = "body"))
  output := id
  agrees i := by simp [Model.snapshotInvalidated, beforeDispatch, bne, Bool.and_assoc]

/-- A session records generations by name. Compare capture, replacement and disposal
    across an arbitrary sequence for the watched entry. -/
inductive DefinitionEvent | replace (v : Option Nat) | capture | close

def definitionStep (v : Option Nat × Option (Option Nat)) : DefinitionEvent → Option Nat × Option (Option Nat)
  | .replace entry => (entry,v.2)
  | .capture => (v.1,some v.1)
  | .close => (v.1,none)

def definitionEvent (k : Model.CardOccurrence) (name : String) : DefinitionEvent → Model.SessionOp
  | .replace v => .signal k (.registry name v)
  | .capture => .signal k (.snapshot true)
  | .close => .signal k (.snapshot false)

def sessionDefinition (k : Model.CardOccurrence) (name : String) : Smh.Refinement
    (Model.sessionProtocol {} (definitionEvent k name))
    (⟨(none,none),definitionStep⟩ : Smh.Machine _ _) where
  state s := ((s.surfaces k).definitions name,(s.surfaces k).captured.map (fun lookup => lookup name))
  event := some
  init := rfl
  step s e := by cases e <;> simp [definitionEvent,definitionStep,Model.sessionProtocol,
    Model.sessionStep,Model.surfaceStep,Model.putAt]

def captureLifetime (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol {} (fun e => .signal k (Model.SurfaceOp.snapshot e))) Model.snapshotLifetime :=
  Model.surfaceProjection k _ Model.CallSurface.snapshot Model.SurfaceOp.snapshot (rfl) (by intros; rfl)

theorem sessionDefinitionMixed (k : Model.CardOccurrence) (name : String) :
    (Model.surfaceSlice k).Tracks ((sessionDefinition k name).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

theorem captureLifetimeMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks ((captureLifetime k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

private def sessionDefinitionDecoder (k : Model.CardOccurrence) (name : String) : Model.DecoderFor (sessionDefinition k name) where
  read
    | .signal j (.registry nm rev) => if j = k ∧ nm = name then some (.replace rev) else none
    | .signal j (.snapshot take) => if j = k then some (if take then .capture else .close) else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all [definitionEvent] <;> grind
  covers := by intro x; cases x <;> simp [definitionEvent] <;> grind

def sessionDefinitionExecution (k : Model.CardOccurrence) (name : String) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution (Model.surfaceSlice k) (sessionDefinition k name) (sessionDefinitionDecoder k name)) :=
  Model.protocolExecutionProjection (Model.surfaceSlice k) (sessionDefinition k name) (sessionDefinitionMixed k name) (sessionDefinitionDecoder k name)

private def captureLifetimeDecoder (k : Model.CardOccurrence) : Model.DecoderFor (captureLifetime k) where
  read
    | .signal j (.snapshot val) => if j = k then some val else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; simp <;> grind

def captureLifetimeExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution (Model.surfaceSlice k) (captureLifetime k) (captureLifetimeDecoder k)) :=
  Model.protocolExecutionProjection (Model.surfaceSlice k) (captureLifetime k) (captureLifetimeMixed k) (captureLifetimeDecoder k)

theorem sessionDefinitionInHost (k : Model.CardOccurrence) (name : String) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionDefinitionExecution k name)) :=
  Model.replayInHost _

theorem captureLifetimeInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (captureLifetimeExecution k)) :=
  Model.replayInHost _

end Side
