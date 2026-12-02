import Proofs

namespace HarnessSecurity.ToolScope
open Pure

/-- A registration at the inspected name. The payload identifies the actual
definition, so same-name shadows are distinguishable. -/
structure Registration (α : Type) where
  definition : α
  conditional : Bool
  deriving DecidableEq, Repr

structure Filter where
  allowNames : Option (List String)
  denyNames : Option (List String)
  deriving DecidableEq, Repr

def permits (f : Filter) (key : String) :=
  !dshRejectFilter f.allowNames.isSome ((f.allowNames.getD []).contains key)
    f.denyNames.isSome ((f.denyNames.getD []).contains key)

structure Layer (α : Type) where
  entry : Option (Registration α)
  filters : List Filter
  deriving DecidableEq, Repr

def emptyLayer : Layer α := ⟨none,[]⟩

def nearest (global : Option (Registration α)) (ancestors : List (Layer α)) :=
  ancestors.foldl (fun acc layer => layer.entry.or acc) global

def passes (key : String) (layers : List (Layer α)) :=
  layers.all (fun l => l.filters.all (permits · key))

/-- ancestors is ordered root to parent. An absent own layer is empty. -/
def visible (key : String) (global : Option (Registration α)) (ancestors : List (Layer α)) (own : Layer α) :=
  own.entry.or (if passes key (ancestors ++ [own]) then nearest global ancestors else none)

def executable (reg : Option (Registration α)) : Option α := do
  let r ← reg
  if r.conditional then none else some r.definition

theorem inherited_iff (key : String) (global : Option (Registration α))
    (as : List (Layer α)) (own : Layer α) (r : Registration α) (noOwn : own.entry = none) :
    visible key global as own = some r ↔
      passes key (as ++ [own]) = true ∧ nearest global as = some r := by
  unfold visible
  rw [noOwn]
  cases h : passes key (as ++ [own]) <;> simp

/-- composeFrom binds a new agent to the retained generation key. The two
agent scopes can thus share a base without a parent-agent scope edge. -/
theorem shared_generation_source (key : String) (global : Option (Registration α))
    (base : List (Layer α)) (agent : Layer α) (r : Registration α) :
    visible key global base agent = some r ↔
      agent.entry = some r ∨ (agent.entry = none ∧ nearest global base = some r ∧
        passes key base = true ∧ agent.filters.all (permits · key) = true) := by
  cases he : agent.entry with
  | none =>
    rw [inherited_iff _ _ _ _ _ he]
    simp [passes,and_comm]
  | some own => simp [visible,he]

theorem child_visible_source (key : String) (global : Option (Registration α))
    (ancestors : List (Layer α)) (parent child : Layer α) (r : Registration α)
    (seen : visible key global (ancestors ++ [parent]) child = some r) :
    child.entry = some r ∨ visible key global ancestors parent = some r := by
  cases hc : child.entry with
  | some own => left; simpa [visible,hc] using seen
  | none =>
    right
    obtain ⟨h,which⟩ := (inherited_iff _ _ _ _ _ hc).mp seen
    have hp : passes key (ancestors ++ [parent]) := by
      unfold passes at h ⊢
      rw [List.all_append] at h
      exact (Bool.and_eq_true_iff.mp h).1
    simpa [visible,hp,nearest,List.foldl_append] using which

theorem child_execution_bounded (key : String) (global : Option (Registration α))
    (as : List (Layer α)) (p c : Layer α) (body : α)
    (run : executable (visible key global (as ++ [p]) c) = some body) :
    executable c.entry = some body ∨ executable (visible key global as p) = some body := by
  cases h : visible key global (as ++ [p]) c with
  | none => simp [h,executable] at run
  | some r =>
    rw [h] at run
    rcases child_visible_source _ _ _ _ _ _ h with own | inherited
    · left; rwa [own]
    · right; rwa [inherited]

end HarnessSecurity.ToolScope
