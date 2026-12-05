import ScopedRegistration
import «DynamicToolsProgram.types»
import Lean.Data.Json

namespace HarnessSecurity.DynamicTools
open ScopedRegistration

/-- One direct use of the original guarded tools object, or disposal of a
    registration previously returned to the caller. Contexts label the Host
    apply sites. Consumers can supply extra JS arguments; the facade ignores
    them, including registration options and a requested read scope. -/
structure Attempt where
  context : Nat
  verb : String
  plain : Bool
  marked : Bool
  name : String
  definition : Nat
  validation : Validation

def installation (a : Attempt) : Install :=
  ⟨a.context,a.name,⟨a.definition,false⟩,a.validation⟩

inductive Action | call (a : Attempt) | dispose (token : Nat)

def edit : Action → Option Edit
  | .dispose t => some (.undo t)
  | .call a =>
    if Pure.dtOwnVerb a.verb = 1 && !Pure.dtRefused a.plain a.marked
    then some (.install (installation a)) else none

def advance (scopeFor : Nat → Option Nat) (scope : Option Nat) (key : String) (i : Nat)
    (old : Option Slot) (op : Action) : Option Slot :=
  match edit op with
  | none => old
  | some e => modify scopeFor scope key i old e

def history (scopeFor : Nat → Option Nat) (scope : Option Nat) (key : String) :
    Nat → Option Slot → List Action → Option Slot
  | _,s,[] => s
  | i,s,op::ops => history scopeFor scope key (i+1) (advance scopeFor scope key i s op) ops

theorem forwards_registration (a : Attempt) :
    edit (.call a) = some (.install (installation a)) ↔
      a.verb = "register" ∧ a.plain = true ∧ a.marked = true := by
  by_cases reg : a.verb = "register" <;> by_cases schemas : a.verb = "schemas" <;>
    by_cases get : a.verb = "get" <;> simp_all [edit,Pure.dtOwnVerb,Pure.dtRefused]

/-- Trace the exact surviving registration to the attempt and token that
    installed it. Metadata reads and refused attempts also occupy positions. -/
theorem live_registration_origin (scopeFor : Nat → Option Nat) (scope : Option Nat) (key : String)
    (base : Nat) (old : Option Slot) (ops : List Action) (seen : Slot)
    (live : history scopeFor scope key base old ops = some seen) :
    old = some seen ∨ ∃ j a, ops[j]? = some (.call a) ∧ a.verb = "register" ∧
      a.plain = true ∧ a.marked = true ∧ seen.token = base+j ∧ seen.call = installation a ∧
      scopeFor a.context = scope ∧ a.name = key ∧ a.validation.accepts = true ∧ key ≠ "run_code" := by
  induction ops generalizing base old with
  | nil => exact Or.inl live
  | cons op rest ih =>
    obtain now | ⟨j,a,pos,detail⟩ := ih (base+1) _ live
    · cases op with
      | dispose t =>
        cases old with
        | none => simp [advance,edit,ScopedRegistration.modify] at now
        | some v =>
          simp [advance,edit,ScopedRegistration.modify,Option.filter] at now
          exact Or.inl (congrArg some now.2)
      | call a =>
        cases h : edit (.call a) with
        | none => exact Or.inl (by simpa [advance,h] using now)
        | some e =>
          have eq : e = .install (installation a) := by
            simp only [edit] at h
            split at h <;> simp_all
          subst e
          obtain ⟨verb,plain,marked⟩ := (forwards_registration a).mp h
          simp only [advance,h,ScopedRegistration.modify] at now
          split at now
          next passed =>
            cases now
            simp [installation,Pure.srReserved] at passed
            exact Or.inr ⟨0,a,by simp,verb,plain,marked,by simp,rfl,by grind,by grind,by grind,by grind⟩
          next => exact Or.inl now
    · exact Or.inr ⟨j+1,a,by simpa using pos,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using detail⟩

/-- Any sequence of direct tools calls made in other application scopes
    leaves this slot untouched, even when the plugins reuse its tool name. -/
theorem other_scopes_preserve_slot (scopeFor : Nat → Option Nat) (scope : Option Nat) (key : String)
    (base : Nat) (old : Option Slot) (calls : List Attempt)
    (separate : ∀ a ∈ calls, scopeFor a.context ≠ scope) :
    history scopeFor scope key base old (calls.map Action.call) = old := by
  induction calls generalizing base old with
  | nil => rfl
  | cons a rest ih =>
    have other := separate a (by simp)
    have tail := fun v (h : v ∈ rest) => separate v (List.mem_cons_of_mem _ h)
    simp only [List.map_cons,history,ih _ _ tail]
    by_cases forward : Pure.dtOwnVerb a.verb = 1 && !Pure.dtRefused a.plain a.marked
    · simp [advance,edit,forward,ScopedRegistration.modify,installation,other]
    · simp [advance,edit,forward]

/-- The parameter snapshot is the observed result of snapshotJsonValue. A
    failed projection anywhere prevents schemas() from returning a list. -/
structure Definition where
  name : String
  description : String
  parameters : Option Lean.Json
  deferred : Bool
  implementation : Nat

structure Schema where
  name : String
  description : String
  parameters : Lean.Json
  deferred : Bool
  deriving BEq

def project (d : Definition) : Option Schema :=
  d.parameters.map fun params => ⟨d.name,d.description,params,d.deferred⟩

def schemas (scopeFor : Nat → Option Nat) (visible : Option Nat → List Definition) (ctx : Nat) :=
  (visible (scopeFor ctx)).mapM project

/-- The outer none denotes an unsuccessful projection; some none is a
    successful lookup with no matching name. -/
def lookup (scopeFor : Nat → Option Nat) (visible : Option Nat → List Definition) (ctx : Nat) (key : String) :=
  (schemas scopeFor visible ctx).map fun rows => rows.find? (fun row => Pure.dtMatches row.name key)

private theorem projected_member (ds : List Definition) (rows : List Schema) (row : Schema)
    (all : ds.mapM project = some rows) (member : row ∈ rows) : ∃ d ∈ ds, project d = some row := by
  induction ds generalizing rows with
  | nil => simp_all
  | cons d ds ih =>
    cases p : project d with
    | none => simp [List.mapM_cons,p] at all
    | some v =>
      cases tail : ds.mapM project with
      | none => simp [List.mapM_cons,p,tail] at all
      | some rs =>
        simp [List.mapM_cons,p,tail] at all
        subst rows
        rcases List.mem_cons.mp member with rfl | rest
        · exact ⟨d,by simp,p⟩
        · obtain ⟨w,inside,pr⟩ := ih rs tail rest
          exact ⟨w,List.mem_cons_of_mem _ inside,pr⟩

theorem lookup_scoped (scopeFor : Nat → Option Nat) (visible : Option Nat → List Definition)
    (ctx : Nat) (key : String) (row : Schema) (found : lookup scopeFor visible ctx key = some (some row)) :
    row.name = key ∧ ∃ d ∈ visible (scopeFor ctx), project d = some row := by
  obtain ⟨rows,all,hit⟩ := Option.map_eq_some_iff.mp found
  have member := List.mem_of_find?_eq_some hit
  have named : row.name = key := by simpa [Pure.dtMatches] using List.find?_some hit
  exact ⟨named,projected_member _ _ _ all member⟩

theorem implementation_private (rows : List Definition) (replace : Nat → Nat) :
    (rows.map (fun d => {d with implementation := replace d.implementation})).mapM project = rows.mapM project := by
  induction rows with
  | nil => rfl
  | cons d ds ih => simp [List.mapM_cons,project,ih]

structure Package where
  client : Bool
  approved : Bool

structure Plugin where
  sessionId : String
  current : Option String
  packages : String → Option Package
  futureApproved : Bool

inductive Route | refused (reason : String) | activate | request (approval : Bool)
  deriving BEq, DecidableEq, Repr

/-- Decision at the model-facing run call. Activate is the call into the
    Host activation service; it can still fail loading the package. -/
def modelRun (registry : String → Option Plugin) (agent pluginId packageId mode : String)
    (starting aborted pending : Bool) : Route := Id.run do
  let some p := registry pluginId | return .refused "plugin-missing"
  if p.sessionId != agent then return .refused "plugin-missing"
  let some pkg := p.packages packageId | return .refused "package-missing"
  if Pure.dtBadMode mode p.current.isSome (p.current == some packageId) then return .refused "invalid-mode"
  if starting then return .refused "transition-in-flight"
  if aborted then return .refused "cancelled"
  if pending then return .refused "transition-in-flight"
  if !pkg.client then return .activate
  return .request (Pure.dtNeedsApproval p.futureApproved pkg.approved)

theorem run_routes (registry : String → Option Plugin) (agent pluginId packageId mode : String)
    (starting aborted pending : Bool) (out : Route) (effect : out = .activate ∨ ∃ b, out = .request b) :
    modelRun registry agent pluginId packageId mode starting aborted pending = out ↔
      ∃ p pkg, registry pluginId = some p ∧ p.sessionId = agent ∧ p.packages packageId = some pkg ∧
        Pure.dtBadMode mode p.current.isSome (p.current == some packageId) = false ∧
        starting = false ∧ aborted = false ∧ pending = false ∧
        (if pkg.client then Route.request (!p.futureApproved && !pkg.approved) else .activate) = out := by
  obtain rfl | ⟨b,rfl⟩ := effect <;>
    cases hp : registry pluginId with
    | none => simp [modelRun,hp]
    | some p =>
      by_cases same : p.sessionId = agent <;> simp [modelRun,hp,same]
      cases pk : p.packages packageId with
      | none => simp
      | some pkg =>
        cases bad : Pure.dtBadMode mode p.current.isSome (p.current == some packageId) <;>
          cases starting <;> cases aborted <;> cases pending <;> cases c : pkg.client <;>
          simp [c,Pure.dtNeedsApproval]

theorem foreign_plugin_refused (registry : String → Option Plugin) (agent pluginId packageId mode : String)
    (starting aborted pending : Bool) (p : Plugin) (atId : registry pluginId = some p) (foreign : p.sessionId ≠ agent) :
    modelRun registry agent pluginId packageId mode starting aborted pending = .refused "plugin-missing" := by
  simp [modelRun,atId,foreign]

end HarnessSecurity.DynamicTools
