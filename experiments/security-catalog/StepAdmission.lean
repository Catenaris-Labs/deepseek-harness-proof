import ToolScope

namespace HarnessSecurity.StepAdmission

/-- Separate identities for the definition object and its registration. -/
structure Identity where
  definition : Nat
  registration : Option Nat
  deriving DecidableEq, BEq, Repr

structure Candidate where
  name : String
  identity : Identity
  conditional : Bool
  result : Option Bool
  abortedAfter : Bool
  deriving DecidableEq, BEq, Repr

/-- none means evaluation or cancellation stopped publication of a set. -/
def enabled (c : Candidate) : Option Bool := do
  if c.abortedAfter then none else
    if !c.conditional then some (Pure.stepEnabled false false)
    else return Pure.stepEnabled true (← c.result)

def collect : List Candidate → Option (List Candidate)
  | [] => some []
  | c::rest => do
    let active ← enabled c
    let rows ← collect rest
    return if active then c::rows else rows

def resolve (aborted : Bool) (input : List Candidate) := if aborted then none else collect input

private theorem collect_exact (input admitted : List Candidate) (ok : collect input = some admitted) (c : Candidate) :
    c ∈ admitted ↔ c ∈ input ∧ enabled c = some true := by
  induction input generalizing admitted with
  | nil => simp_all [collect]
  | cons x xs ih =>
    cases hx : enabled x with
    | none => simp [collect,hx] at ok
    | some b =>
      cases hr : collect xs with
      | none => simp [collect,hx,hr] at ok
      | some tail =>
        have h := ih tail hr
        cases b <;> simp_all [collect] <;> grind

theorem activation_failure_unpublished (input : List Candidate) (bad : Candidate)
    (present : bad ∈ input) (fail : enabled bad = none) (early : Bool) : resolve early input = none := by
  cases early
  · simp only [resolve,Bool.false_eq_true,ite_false]
    induction input with
    | nil => simp at present
    | cons x xs ih =>
      rcases List.mem_cons.mp present with rfl | h
      · simp [collect,fail]
      · cases hx : enabled x <;> simp [collect,hx,ih h]
  · simp [resolve]

def sameRegistration (old : Identity) (now : Option Identity) : Bool := match now with
  | none => false
  | some cur => Pure.stepSameRegistration (cur.definition == old.definition) (cur.registration == old.registration)

private theorem matches_iff (a : Identity) (b : Option Identity) : sameRegistration a b = true ↔ b = some a := by
  cases a; cases b with
  | none => simp [sameRegistration]
  | some b => cases b; simp [sameRegistration,Pure.stepSameRegistration]

def view (closed : Bool) (owner reader : Nat) (now : String → Option Identity) (admitted : List Candidate) :=
  if Pure.stepBlocksScope closed (reader == owner) then [] else admitted.filter (fun c => sameRegistration c.identity (now c.name))

theorem usable_iff (closed aborted : Bool) (owner reader : Nat) (now : String → Option Identity)
    (rows admitted : List Candidate) (acquired : resolve aborted rows = some admitted) (c : Candidate) :
    c ∈ view closed owner reader now admitted ↔
    closed = false ∧ reader = owner ∧ c ∈ rows ∧ enabled c = some true ∧ now c.name = some c.identity := by
  cases aborted <;> simp [resolve] at acquired
  have h := collect_exact _ _ acquired c
  cases closed <;> by_cases same : reader = owner <;>
    simp [view,Pure.stepBlocksScope,same,h,matches_iff,and_assoc]

theorem wrong_scope_or_closed (closed : Bool) (owner reader : Nat) (now : String → Option Identity)
    (admitted : List Candidate) (unavailable : closed = true ∨ reader ≠ owner) :
    view closed owner reader now admitted = [] := by
  rcases unavailable with h | h <;> simp [h,view,Pure.stepBlocksScope]

/-- A child attached to a retained preset generation can use only a currently
visible registration that its own step originally admitted. -/
theorem shared_child_source (key : String) (g : Option (ToolScope.Registration Identity))
    (as : List (ToolScope.Layer Identity)) (child : ToolScope.Layer Identity)
    (now : String → Option Identity) (snapshot : now key = (ToolScope.visible key g as child).map (·.definition))
    (rows admitted : List Candidate) (c : Candidate) (named : c.name = key)
    (closed aborted : Bool) (owner reader : Nat) (acquired : resolve aborted rows = some admitted)
    (used : c ∈ view closed owner reader now admitted) :
    reader = owner ∧ enabled c = some true ∧ ∃ r : ToolScope.Registration Identity, r.definition = c.identity ∧
      (child.entry = some r ∨ (child.entry = none ∧ ToolScope.nearest g as = some r ∧
       ToolScope.passes key as = true ∧ child.filters.all (ToolScope.permits · key) = true)) := by
  obtain ⟨_,scope,_,activated,current⟩ := (usable_iff _ _ _ _ _ _ _ acquired _).mp used
  rw [named,snapshot] at current
  cases v : ToolScope.visible key g as child with
  | none => simp [v] at current
  | some r =>
    exact ⟨scope,activated,r,by simpa [v] using current,(ToolScope.shared_generation_source _ _ _ _ _).mp v⟩

end HarnessSecurity.StepAdmission
