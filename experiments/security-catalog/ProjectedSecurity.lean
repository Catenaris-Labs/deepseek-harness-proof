import ProjectionBodies
import Proofs

namespace HarnessSecurity.ProjectedSecurity

open Projection

/-- A modeled DSH inheritance check grants only when every layer allows. -/
theorem inherited_grant (layers : Array Bool) :
    (ProjectedBodies.dshInherited (.value layers)).checked = some true ↔
      (ProjectedBodies.dshInherited (.value layers)).admissible = true ∧ (∀ b ∈ layers, b = true) := by
  rw [checked_iff, ProjectedBodies.dshInherited_correct, dsh_inherited_only_if_all]
  rfl

/-- Observe the result (including rejection by the interpreter) for each
    credential in the original order. Only its secret payload varies. -/
def listed (view : Expr String → Expr String → Expr String → Expr (Array String))
    (rows : List Credential) (payload : Credential → String) :=
  rows.map fun row => (view (.value row.key) (.value row.tag) (.value (payload row))).checked

theorem credential_list_noninterference (rows : List Credential) (left right : Credential → String) :
    listed ProjectedBodies.piReadOnlyInfo rows left = listed ProjectedBodies.piReadOnlyInfo rows right ∧
    listed ProjectedBodies.piStoredInfo rows left = listed ProjectedBodies.piStoredInfo rows right ∧
    listed ProjectedBodies.dshRecordInfo rows left = listed ProjectedBodies.dshRecordInfo rows right :=
  ⟨rfl, rfl, rfl⟩

/-- DSH recovery distinguishes a recorded start from an absent start when the
    result is missing. Neither branch reports a successful outcome. -/
theorem recovery_evidence (started : Bool) :
    ((ProjectedBodies.dshRepairCode (.value started)).checked = some "TOOL_OUTCOME_UNKNOWN" ↔ started = true) ∧
    ((ProjectedBodies.dshRepairCode (.value started)).checked = some "TOOL_NOT_STARTED" ↔ started = false) := by
  cases started <;> decide

end HarnessSecurity.ProjectedSecurity
