import Unit1
import Unit2
import Unit37
namespace Unit49

/-- The pinned Native path resolves an unknown name at dispatch. -/
theorem ghost_no_body (i : Unit1.Input) (h : i.tool = .ghost) :
    (Unit1.semantics .late i).runs = false := Unit1.unknown_never_runs _ _ h

theorem ghost_can_be_asked :
    let i : Unit1.Input := ⟨.ghost,.ask,some .allowedOnce,true,[],.none,.next⟩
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
  root : String
  name : String
  args : String -- canonical content in this abstract model
  deriving DecidableEq

def bound (grant : Bool) (approved body : Invocation) :=
  Unit37.authorized grant approved.identity body.identity && decide (approved = body)

theorem binding_requires_same_invocation (grant : Bool) (a b : Invocation) :
    bound grant a b = true ↔ grant = true ∧ a = b := by
  cases grant <;> simp [bound,Unit37.authorized] <;> grind

theorem changed_parent_requires_new_binding (a b : Invocation) (h : a.parentToken ≠ b.parentToken) :
    bound true a b = false := by
  have ne : a ≠ b := fun eq => h (congrArg Invocation.parentToken eq)
  simp [bound,ne]

theorem changed_root_requires_new_binding (a b : Invocation) (h : a.root ≠ b.root) :
    bound true a b = false := by
  have ne : a ≠ b := fun eq => h (congrArg Invocation.root eq)
  simp [bound,ne]
namespace BodyEntry

open Unit1

/-- The normal Native gate after a real grant. "echo" means the lookup in this
    two-tool model resolved a registered body. The abort field is the phase of
    cancellation, so "body" and "after" do not preclude entry. -/
theorem granted_entry_iff (i : Input) (asked : (semantics .late i).asked = true)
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

private def approved (wrapper : Wrapper) : Input :=
  ⟨.echo, .ask, some .allowedOnce, true, [], .none, wrapper⟩

/-- This projection includes the answer and the guard count in addition to
    success/failure. Two ordinary approved evaluations still collide. -/
def settlementView (i : Input) :=
  let o := semantics .late i
  (o.asked, if o.asked then i.approval else none, o.guardsCalled, o.err)

theorem approved_success_both_paths :
    settlementView (approved .next) = (true, some .allowedOnce, 0, none) ∧
    settlementView (approved .short) = settlementView (approved .next) ∧
    (semantics .late (approved .next)).runs = true ∧
    (semantics .late (approved .short)).runs = false := by decide

theorem settlement_cannot_decide_entry :
    ¬ ∃ f : (Bool × Option Answer × Nat × Option Err) → Bool,
      ∀ i, f (settlementView i) = (semantics .late i).runs := by
  rintro ⟨f, correct⟩
  obtain ⟨_, equalViews, entered, skipped⟩ := approved_success_both_paths
  have forward := correct (approved .next)
  have short := correct (approved .short)
  rw [equalViews, skipped] at short
  rw [entered, short] at forward
  contradiction

end BodyEntry
end Unit49
