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

end Side
