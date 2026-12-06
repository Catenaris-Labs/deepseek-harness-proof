import StepAdmission
import «RestrictionProgram.def»

namespace HarnessSecurity.RestrictionHistory

open ToolScope

/-- Ordinary allow/deny arrays are copied to Sets before the effect is registered.
    Membership is insensitive to duplicate entries. -/
structure Request where
  scope : Option Nat
  filter : Filter
  known : List String
  deriving Repr, DecidableEq

def names (r : Request) := r.filter.allowNames.getD [] ++ r.filter.denyNames.getD []

def check (r : Request) :=
  Pure.restrictionCheck r.scope.isSome r.filter.allowNames.isSome r.filter.denyNames.isSome
    ((names r).contains Pure.restrictionReserved) ((names r).any (!r.known.contains ·))

theorem method_correct (a b c d e : Bool) :
    restrictionCheck a b c d e = some (Pure.restrictionCheck a b c d e) ∧
    restrictionReserved = some Pure.restrictionReserved := ⟨rfl, rfl⟩

theorem accepted_iff (r : Request) :
    check r = "accepted" ↔ r.scope.isSome = true ∧
      (r.filter.allowNames.isSome = true ∨ r.filter.denyNames.isSome = true) ∧
      "run_code" ∉ names r ∧ ∀ k ∈ names r, k ∈ r.known := by
  have result (a b c d e : Bool) : Pure.restrictionCheck a b c d e = "accepted" ↔
      a = true ∧ (b = true ∨ c = true) ∧ d = false ∧ e = false := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
  rw [check,result]
  simp [Pure.restrictionReserved,List.any_eq_false]

/-- Membership in view.restrictableNames. Repeated names from different
    scopes represent one Map key for the purposes of validation. -/
def registryNames (global : List String) (layers : List (Nat × List String)) (own : Option Nat) :=
  global ++ ((layers.filter (fun v => some v.1 != own)).flatMap Prod.snd)

theorem admitted_from_registry (global : List String) (layers : List (Nat × List String))
    (own : Option Nat) (f : Filter) :
    let req : Request := ⟨own,f,registryNames global layers own⟩
    check req = "accepted" ↔ own.isSome = true ∧
      (f.allowNames.isSome = true ∨ f.denyNames.isSome = true) ∧
      "run_code" ∉ names req ∧ ∀ k ∈ names req,
        k ∈ global ∨ ∃ v ∈ layers, some v.1 ≠ own ∧ k ∈ v.2 := by
  dsimp only
  rw [accepted_iff]
  simp [registryNames]
  grind

structure Binding where
  token : Nat
  scope : Nat
  filter : Filter
  deriving DecidableEq, Repr

inductive Event where
  | request (r : Request) (installed : Bool)
  | dispose (token : Nat)
  deriving DecidableEq, Repr

/-- installed records the external effect runner reaching the append. A
    failure before that point leaves no binding. -/
def added (index : Nat) : Event → Option Binding
  | .request r installed => do
    let scope ← r.scope
    if installed && check r == "accepted" then some ⟨index,scope,r.filter⟩ else none
  | .dispose _ => none

def keeps (b : Binding) : Event → Bool
  | .dispose token => b.token != token
  | .request .. => true

def step (index : Nat) (old : List Binding) (e : Event) :=
  old.filter (keeps · e) ++ (added index e).toList

/-- Histories have the latest event at the head. A token is the position
    from the beginning, modeling a fresh Symbol for every successful append. -/
def active : List Event → List Binding
  | [] => []
  | e :: older => step older.length (active older) e

theorem binding_origin (history : List Event) (b : Binding) :
    b ∈ active history ↔ ∃ later event earlier, history = later ++ event :: earlier ∧
      added earlier.length event = some b ∧ ∀ e ∈ later, keeps b e = true := by
  induction history with
  | nil => simp [active]
  | cons e es ih =>
    simp only [active,step,List.mem_append,List.mem_filter,Option.mem_toList]
    constructor
    · rintro (⟨member,held⟩ | new)
      · obtain ⟨later,event,earlier,eq,add,ok⟩ := ih.mp member
        exact ⟨e::later,event,earlier,congrArg (e :: ·) eq,add, List.forall_mem_cons.mpr ⟨held,ok⟩⟩
      · exact ⟨[],e,es,rfl,new,by simp⟩
    · rintro ⟨later,event,earlier,eq,add,ok⟩
      cases later with
      | nil => cases eq; exact Or.inr add
      | cons x xs =>
        cases eq
        exact Or.inl ⟨ih.mpr ⟨xs,event,earlier,rfl,add,fun y hy => ok y (by simp [hy])⟩,
          ok _ (by simp)⟩

theorem append_evidence (n : Nat) (event : Event) (b : Binding) (h : added n event = some b) :
    ∃ r, event = .request r true ∧ r.scope = some b.scope ∧ b.token = n ∧
      b.filter = r.filter ∧ check r = "accepted" := by
  cases event with
  | dispose => simp [added] at h
  | request r installed =>
    cases hs : r.scope with
    | none => simp [added,hs] at h
    | some s =>
      by_cases valid : check r = "accepted" <;> cases installed <;> simp [added,hs,valid] at h
      subst b
      exact ⟨r,rfl,hs,rfl,rfl,valid⟩

/-- Materialize the active restrictions at a scope. Entries are the captured
    registrations at the inspected name; local registrations shadow inherited ones. -/
def filtersAt (live : List Binding) (scope : Nat) :=
  (live.filter (fun b => b.scope == scope)).map Binding.filter

def layer (live : List Binding) (v : Nat × Option (Registration α)) : Layer α :=
  ⟨v.2, filtersAt live v.1⟩

def view (live : List Binding) (key : String) (global : Option (Registration α))
    (ancestors : List (Nat × Option (Registration α))) (own : Nat × Option (Registration α)) :=
  visible key global (ancestors.map (layer live)) (layer live own)

private theorem nearest_eq (live : List Binding) (a : List (Nat × Option (Registration α)))
    (g : Option (Registration α)) : nearest g (a.map (layer live)) = nearest g (a.map (layer [])) := by
  induction a generalizing g with
  | nil => rfl
  | cons x xs ih => exact ih (x.2.or g)

private theorem passes_iff (live : List Binding) (key : String) (a : List (Nat × Option (Registration α))) :
    passes key (a.map (layer live)) = true ↔
    ∀ b ∈ live, b.scope ∈ a.map Prod.fst → permits b.filter key = true := by
  simp [passes,layer,filtersAt,List.all_eq_true]
  grind

theorem view_iff (live : List Binding) (key : String) (g : Option (Registration α))
    (a : List (Nat × Option (Registration α))) (o : Nat × Option (Registration α)) (r : Registration α) :
    view live key g a o = some r ↔ o.2 = some r ∨ (o.2 = none ∧
      nearest g (a.map (layer [])) = some r ∧
      ∀ b ∈ live, b.scope ∈ (a ++ [o]).map Prod.fst → permits b.filter key = true) := by
  have gates := passes_iff live key (a ++ [o])
  simp only [List.map_append,List.map_cons,List.map_nil] at gates
  cases ho : o.2 with
  | some x => simp [view,visible,layer,ho]
  | none =>
    rw [view, inherited_iff _ _ _ _ _ (show (layer live o).entry = none from ho), nearest_eq, gates]
    simp [and_comm]

theorem install_cannot_grant (n : Nat) (live : List Binding) (req : Request) (installed : Bool)
    (key : String) (g : Option (Registration α)) (a : List (Nat × Option (Registration α)))
    (o : Nat × Option (Registration α)) (r : Registration α)
    (after : view (step n live (.request req installed)) key g a o = some r) :
    view live key g a o = some r := by
  rw [view_iff] at after ⊢
  rcases after with own | ⟨own,near,ok⟩
  · exact Or.inl own
  · exact Or.inr ⟨own,near,fun b hb => ok b (by simp [step,keeps,hb])⟩

theorem dispose_idempotent (n m token : Nat) (live : List Binding) :
    step m (step n live (.dispose token)) (.dispose token) = step n live (.dispose token) := by
  simp [step,added,List.filter_filter]

theorem newly_visible_after_dispose (n token : Nat) (live : List Binding)
    (key : String) (g : Option (Registration α)) (a : List (Nat × Option (Registration α)))
    (o : Nat × Option (Registration α)) (r : Registration α)
    (before : view live key g a o ≠ some r)
    (after : view (step n live (.dispose token)) key g a o = some r) :
    o.2 = none ∧ ∃ b ∈ live, b.token = token ∧ b.scope ∈ (a ++ [o]).map Prod.fst ∧
      permits b.filter key = false := by
  have was := fun h => before ((view_iff live key g a o r).mpr h)
  rw [view_iff] at after
  rcases after with own | ⟨own,near,ok⟩
  · exact (was (Or.inl own)).elim
  · refine ⟨own,?_⟩
    by_contra! h
    apply was
    refine Or.inr ⟨own,near,?_⟩
    intro b hb onPath
    by_cases same : b.token = token
    · simpa using h b hb same onPath
    · exact ok b (by simp [step,added,keeps,hb,same]) onPath

/-- If undo alone restored an inherited definition, the handle must come
    from an accepted restriction at the exact earlier position. Its mask
    denied this key and no intervening event had already removed it. -/
theorem restored_origin (history : List Event) (token : Nat)
    (key : String) (g : Option (Registration α)) (a : List (Nat × Option (Registration α)))
    (o : Nat × Option (Registration α)) (r : Registration α)
    (before : view (active history) key g a o ≠ some r)
    (after : view (active (.dispose token :: history)) key g a o = some r) :
    ∃ later req earlier scope, history = later ++ .request req true :: earlier ∧
      token = earlier.length ∧ req.scope = some scope ∧ scope ∈ (a ++ [o]).map Prod.fst ∧
      check req = "accepted" ∧ permits req.filter key = false ∧ .dispose token ∉ later := by
  obtain ⟨_,b,live,id,onPath,denies⟩ := newly_visible_after_dispose _ _ _ _ _ _ _ _ before after
  obtain ⟨later,event,earlier,events,add,remains⟩ := (binding_origin history b).mp live
  obtain ⟨req,issued,scope,position,mask,valid⟩ := append_evidence _ _ _ add
  subst event
  refine ⟨later,req,earlier,b.scope,events,id.symm.trans position,scope,onPath,valid,mask ▸ denies,?_⟩
  intro dropped
  have held := remains (.dispose token) dropped
  simp [keeps,id] at held

theorem restored_executable (history : List Event) (token : Nat)
    (key : String) (g : Option (Registration α)) (a : List (Nat × Option (Registration α)))
    (o : Nat × Option (Registration α)) (body : α)
    (before : executable (view (active history) key g a o) ≠ some body)
    (after : executable (view (active (.dispose token :: history)) key g a o) = some body) :
    ∃ later req earlier scope, history = later ++ .request req true :: earlier ∧
      token = earlier.length ∧ req.scope = some scope ∧ scope ∈ (a ++ [o]).map Prod.fst ∧
      check req = "accepted" ∧ permits req.filter key = false ∧ .dispose token ∉ later := by
  cases selected : view (active (.dispose token :: history)) key g a o with
  | none => simp [selected,executable] at after
  | some r =>
    apply restored_origin history token key g a o r _ selected
    intro matching
    exact before (by rwa [matching,← selected])

/-- The per-name snapshot of the live registry read by the acquired step. -/
abbrev StepEntry := Registration StepAdmission.Identity
structure Directory where
  global : String → Option StepEntry
  ancestors : String → List (Nat × Option StepEntry)
  own : String → Nat × Option StepEntry

def identityAt (d : Directory) (live : List Binding) (key : String) :=
  (view live key (d.global key) (d.ancestors key) (d.own key)).map (·.definition)

/-- Restoring visibility in an existing step requires the original successful
    activation as well as removal of the live blocker. -/
theorem restored_step (d : Directory) (history : List Event) (token : Nat)
    (owner reader : Nat) (closed aborted : Bool) (rows admitted : List StepAdmission.Candidate)
    (c : StepAdmission.Candidate) (acquired : StepAdmission.resolve aborted rows = some admitted)
    (before : c ∉ StepAdmission.view closed owner reader (identityAt d (active history)) admitted)
    (after : c ∈ StepAdmission.view closed owner reader (identityAt d (active (.dispose token :: history))) admitted) :
    closed = false ∧ reader = owner ∧ c ∈ rows ∧ StepAdmission.enabled c = some true ∧
    ∃ later req earlier scope, history = later ++ .request req true :: earlier ∧ token = earlier.length ∧
      req.scope = some scope ∧ scope ∈ ((d.ancestors c.name) ++ [d.own c.name]).map Prod.fst ∧
      check req = "accepted" ∧ permits req.filter c.name = false ∧ .dispose token ∉ later := by
  obtain ⟨openStep,sameReader,candidate,enabled,now⟩ := (StepAdmission.usable_iff _ _ _ _ _ _ _ acquired _).mp after
  refine ⟨openStep,sameReader,candidate,enabled,?_⟩
  unfold identityAt at now
  cases slot : view (active (.dispose token :: history)) c.name (d.global c.name)
      (d.ancestors c.name) (d.own c.name) with
  | none => simp [slot] at now
  | some r =>
    apply restored_origin history token c.name (d.global c.name) (d.ancestors c.name) (d.own c.name) r _ slot
    intro earlier
    apply before
    apply (StepAdmission.usable_iff _ _ _ _ _ _ _ acquired _).mpr
    exact ⟨openStep,sameReader,candidate,enabled,by simpa only [identityAt,earlier,slot] using now⟩

end HarnessSecurity.RestrictionHistory
