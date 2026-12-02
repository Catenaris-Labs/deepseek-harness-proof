import Presets
import Approval

namespace HarnessSecurity.Delegation
open Pure Presets

structure Captured where
  identity : Option String
  sandbox : Option String
  approval : Option String
  deriving DecidableEq, Repr

def capture (name sandbox : Option String) (hasApproval : Bool) : Captured :=
  ⟨name.filter delegatedPresetAllowed, sandbox,
   if hasApproval then some (dshChildApproval hasApproval) else none⟩

def writes (c : Captured) : List Presets.Event :=
  c.sandbox.toList.map .sandbox ++ c.approval.toList.map .policy ++ c.identity.toList.map .preset

def replay (s : State) (c : Captured) := (writes c).foldl applyEvent s

theorem identity_from_parent (name sandbox : Option String) (service : Bool) (n : String) :
    (capture name sandbox service).identity = some n ↔
      name = some n ∧ (n = "auto" ∨ n = "danger-full-access") := by
  cases name with
  | none => simp [capture]
  | some p =>
    by_cases a : p = "auto" <;> by_cases d : p = "danger-full-access" <;>
      simp_all [capture,delegatedPresetAllowed]

theorem seed_exact (s : State) (c : Captured) :
    replay s c = { s with sandbox := c.sandbox.or s.sandbox, approval := c.approval.or s.approval,
                          preset := c.identity.or s.preset } := by
  rcases c with ⟨n,m,p⟩
  cases n <;> cases m <;> cases p <;> rfl

theorem inherited_sandbox (s : State) (name sandbox : Option String) (hasApproval : Bool) :
    (replay s (capture name sandbox hasApproval)).sandbox = sandbox.or s.sandbox := by
  rw [seed_exact]; rfl

/-- No later approval override: a child's mediated native call cannot enter
on an ask under the policy produced by the capture and replay above. -/
theorem child_body_requires_direct_allow (s : State) (name sandbox : Option String)
    (fallback gate : String) (q : Approval.Question) (stages : Approval.Stages) :
    let policy := (replay s (capture name sandbox true)).approval.getD fallback
    Approval.admitsBody gate {q with policy} stages = true ↔ gate = "allow" ∧ Approval.runnable stages := by
  simp [seed_exact,capture,dshChildApproval,Approval.tool_body_iff,Approval.accepted]

end HarnessSecurity.Delegation
