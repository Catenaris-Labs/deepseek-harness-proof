import DispatchReport
import «ResultOwnerProgram.types»

namespace HarnessSecurity.ResultOwner
open Lean Pure ToolCompletion DispatchReport

/-- Newest first, one entry for each completed markCanonical on this pipeline.
Labels represent live object and Symbol identity, independent of public call IDs. -/
abbrev Marks := List (Nat × Nat)

def owner (object : Nat) : Marks → Option Nat
  | [] => none
  | (key, token) :: rest => if object = key then some token else owner object rest

def route (history : Marks) (object token : Nat) (r : Record) :=
  roRoute (owner object history == some token) (isFailure r)

theorem reuse_iff (history : Marks) (object token : Nat) (r : Record) :
    route history object token r = "reuse" ↔ owner object history = some token := by
  by_cases h : owner object history = some token <;>
    cases failed : isFailure r <;> simp [route,roRoute,h,failed]

theorem intervening_marks (newer history : Marks) (object : Nat)
    (separate : ∀ p ∈ newer, p.1 ≠ object) :
    owner object (newer ++ history) = owner object history := by
  induction newer with
  | nil => rfl
  | cons p ps ih =>
    have neq := separate p (by simp)
    have tail := ih (fun q h => separate q (by simp [h]))
    simp [owner, Ne.symm neq, tail]

theorem latest_mark_iff (newer history : Marks) (object issuer current : Nat) (r : Record)
    (separate : ∀ p ∈ newer, p.1 ≠ object) :
    route (newer ++ (object,issuer) :: history) object current r = "reuse" ↔ issuer = current := by
  rw [reuse_iff, intervening_marks _ _ _ separate]
  simp [owner]

/-- The owning tool lookup, value snapshot, output validation and rendering
either throw, or return the detached value and its presentation. -/
structure Checked where
  value : Json
  view : Projection

abbrev Contract := Json → Except Raised Checked

def normalized (history : Marks) (object token : Nat) (contract : Contract) (r : Record) : Around :=
  if route history object token r = "validate" then
    match r.status with
    | .success value _ =>
      match contract value with
      | .error e => .raised e
      | .ok c => .returned ⟨.success c.value c.view.concludes,c.view.content,c.view.metadata,r.contexts⟩
    | .failure _ => .returned r
  else .returned r

/-- The success branch first marks the contract result and then its spread
copy. The error branch marks one new object. A cache hit returns the input.
The two fresh identities represent the allocations in a completed call
on stable, materializable records. Log order is newest first. -/
structure Commit where
  writes : Marks
  result : Option Nat
  deriving BEq

def commit (history : Marks) (object token intermediate output : Nat) (contract : Contract) (r : Record) : Commit :=
  match normalized history object token contract r with
  | .raised _ => ⟨[],none⟩
  | .returned _ =>
    if route history object token r = "reuse" then ⟨[],some object⟩
    else if isFailure r then ⟨[(output,token)],some output⟩
    else ⟨[(output,token),(intermediate,token)],some output⟩

theorem returned_object_owned (history : Marks) (object token intermediate output key : Nat)
    (contract : Contract) (r : Record)
    (returned : (commit history object token intermediate output contract r).result = some key) :
    owner key ((commit history object token intermediate output contract r).writes ++ history) = some token := by
  unfold commit at *
  cases n : normalized history object token contract r <;> simp only [n] at returned ⊢
  case raised => contradiction
  case returned =>
    by_cases cache : route history object token r = "reuse"
    · simp [cache] at returned
      subst key
      simpa [cache] using (reuse_iff history object token r).mp cache
    · cases f : isFailure r <;> simp [cache,f] at returned ⊢ <;> subst key <;> simp [owner]

theorem repeat_reuses_result (history : Marks) (object token intermediate output key : Nat)
    (contract : Contract) (r nextView : Record)
    (returned : (commit history object token intermediate output contract r).result = some key) :
    route ((commit history object token intermediate output contract r).writes ++ history) key token nextView = "reuse" :=
  (reuse_iff _ _ _ _).mpr (returned_object_owned _ _ _ _ _ _ _ _ returned)

def withDeferred (prior : List Json) : Around → Around
  | .returned r => .returned (if prior.isEmpty then r else {r with contexts := some (prior ++ r.contexts.getD [])})
  | .raised e => .raised e

def final (history : Marks) (object token : Nat) (contract : Contract) (r : Record)
    (prior : List Json) (env : ToolCompletion.Environment) (c late started : Bool) :=
  finishReport env c late started (withDeferred prior (normalized history object token contract r))

theorem own_object_reused (history : Marks) (object token : Nat) (contract : Contract) (r : Record)
    (h : owner object history = some token) : normalized history object token contract r = .returned r := by
  simp [normalized,(reuse_iff history object token r).mpr h]

theorem foreign_success_checked (history : Marks) (object token : Nat) (contract : Contract) (r : Record)
    (v : Json) (concludes : Bool) (success : r.status = .success v concludes)
    (foreign_ : owner object history ≠ some token) :
    normalized history object token contract r =
      match contract v with
      | .error e => .raised e
      | .ok c => .returned ⟨.success c.value c.view.concludes,c.view.content,c.view.metadata,r.contexts⟩ := by
  simp [normalized,route,roRoute,foreign_,isFailure,success]

theorem failure_fields_retained (history : Marks) (object token : Nat) (contract : Contract) (r : Record)
    (e : Json) (h : r.status = .failure e) : normalized history object token contract r = .returned r := by
  cases found : owner object history == some token <;> simp [normalized,route,roRoute,found,isFailure,h]

/-- Across distinct invocations, arbitrary changes to the old success content,
metadata and conclusion flag are invisible in the final report if the proposed
value and extra contexts agree. Completion may include cancellation, blocking
policy or a failing content transform; both runs use the same hook behavior. -/
theorem foreign_presentation_independent (history : Marks) (object issuer current : Nat)
    (contract : Contract) (a b : Record) (v : Json) (ca cb : Bool)
    (ha : a.status = .success v ca) (hb : b.status = .success v cb)
    (ctx : a.contexts = b.contexts) (owned : owner object history = some issuer) (ne : issuer ≠ current)
    (prior : List Json) (env : ToolCompletion.Environment) (c late started : Bool) :
    final history object current contract a prior env c late started =
    final history object current contract b prior env c late started := by
  have different : owner object history ≠ some current := by simpa [owned] using ne
  unfold final
  rw [foreign_success_checked _ _ _ _ _ _ _ ha different, foreign_success_checked _ _ _ _ _ _ _ hb different, ctx]

theorem rejected_value_skips_post (history : Marks) (object token : Nat) (contract : Contract) (r : Record)
    (v : Json) (concludes : Bool) (e : Raised) (hs : r.status = .success v concludes)
    (foreign_ : owner object history ≠ some token) (reject : contract v = .error e)
    (prior : List Json) (env : ToolCompletion.Environment) (c late started : Bool) :
    final history object token contract r prior env c late started =
      recover (transform env.finalize (outerCatch c started e)) := by
  unfold final
  rw [foreign_success_checked _ _ _ _ _ _ _ hs foreign_,reject]
  exact wrapper_report_to_completion env c late started e

end HarnessSecurity.ResultOwner
