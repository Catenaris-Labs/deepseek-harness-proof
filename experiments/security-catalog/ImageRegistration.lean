import ImagePresetAuthority
import NativeLookupSource

namespace HarnessSecurity.ImageRegistration
open ScopedRegistration WebFsSurface StepAdmission

inductive Site | fs | other deriving Repr, DecidableEq, BEq

/-- Annotate existing registration edits at their point of emission. The index
    therefore also distinguishes registrations of the same definition object. -/
def journal (win profile : Bool) (changes : List Change) : List (Site × Edit) :=
  changes.flatMap fun change =>
    let site := match change with | .fs .. => Site.fs | .external _ => .other
    (edits WebDefaultAgent.preset win profile change).map (site, ·)

theorem erase_sites (win profile : Bool) (changes : List Change) :
    (journal win profile changes).map Prod.snd = changes.flatMap (edits WebDefaultAgent.preset win profile) := by
  induction changes with
  | nil => rfl
  | cons head tail ih =>
    cases head <;> simp_all [journal,List.map_flatMap,List.flatMap_cons,Function.comp_def]

structure Registry where
  windows : Bool
  profile : Bool
  changes : List Change
  scopeFor : Nat → Option Nat
  ancestors : Chain
  actor : Nat
  filters : List ToolScope.Filter

def Registry.log (r : Registry) := journal r.windows r.profile r.changes
def Registry.current (r : Registry) (key : String) :=
  lookup r.scopeFor (r.log.map Prod.snd) r.ancestors r.actor r.filters key

/-- In a resolved model step, the map retains both the definition object and
    registration identities. An omitted set follows the live unconditional view. -/
inductive Selection
  | live
  | step (owner : Nat) (closed aborted : Bool) (rows : List Candidate)

def executable (r : Registry) (s : Selection) (key : String) : Option Identity :=
  let now := fun k => (r.current k).map (·.definition)
  match s with
  | .live => ToolScope.executable (r.current key)
  | .step owner closed aborted rows => do
    let admitted ← resolve aborted rows
    let selected ← (view closed owner r.actor now admitted).find? (fun c => c.name == key)
    return selected.identity

theorem selected_current (r : Registry) (s : Selection) (key : String) (id : Identity)
    (issued : executable r s key = some id) :
    ∃ reg, r.current key = some reg ∧ reg.definition = id := by
  cases s with
  | live =>
    cases cur : r.current key with
    | none => simp [executable,ToolScope.executable,cur] at issued
    | some reg =>
      cases cond : reg.conditional <;> simp_all [executable,ToolScope.executable]
  | step owner closed aborted rows =>
    let now := fun k => (r.current k).map (·.definition)
    obtain ⟨admitted,acquired,rest⟩ := Option.bind_eq_some_iff.mp issued
    obtain ⟨c,hit,ret⟩ := Option.bind_eq_some_iff.mp rest
    have name : c.name = key := by simpa using List.find?_some hit
    have used : c ∈ view closed owner r.actor now admitted := List.mem_of_find?_eq_some hit
    obtain ⟨_,_,_,_,current⟩ := (usable_iff _ _ _ _ _ _ _ acquired _).mp used
    have eq : (r.current key).map (·.definition) = some id := by
      simpa only [name,Option.some.inj ret] using current
    cases reg : r.current key with
    | none => simp [reg] at eq
    | some v => exact ⟨v,rfl,by simpa [reg] using eq⟩

theorem selected_install (r : Registry) (s : Selection) (key : String) (id : Identity)
    (issued : executable r s key = some id) :
    ∃ n site v layer, r.log[n]? = some (site,.install v) ∧
      id = ⟨v.entry.definition,some n⟩ ∧ v.name = key ∧ v.checks.accepts = true ∧
      r.scopeFor v.context = layer ∧
      (layer = some r.actor ∨ layer = none ∨ ∃ p ∈ r.ancestors, layer = some p.1) := by
  obtain ⟨reg,found,defn⟩ := selected_current _ _ _ _ issued
  obtain ⟨layer,within,here⟩ := lookup_member _ _ _ _ _ _ _ found
  cases cur : localSlot r.scopeFor layer key 0 none (r.log.map Prod.snd) with
  | none => simp [entryAt,cur] at here
  | some slot =>
    have regEq : ToolScope.Registration.mk (slotId slot) slot.call.entry.conditional = reg := by
      simpa [entryAt,cur] using here
    obtain old | ⟨n,edit,token,scope,name,valid,_⟩ := registration_history _ _ _ _ _ _ _ cur
    · contradiction
    rw [List.getElem?_map] at edit
    cases row : r.log[n]? with
    | none => simp [row] at edit
    | some rowValue =>
      obtain ⟨site,op⟩ := rowValue
      have exactOp : op = .install slot.call := by simpa [row] using edit
      subst op
      exact ⟨n,site,slot.call,layer,row,by simpa [slotId,token] using
        (defn.symm.trans (congrArg ToolScope.Registration.definition regEq).symm),name,valid,scope,within⟩

/-- The native executor constructs the pipeline with the default empty source.
    Feed the actual branch program the acquired-step result or the live maps.
    The stock view builds its visible definition and registration maps together. -/
def dispatch (r : Registry) (s : Selection) (key : String) :=
  let current := r.current key
  let snapshot := (current.any (·.conditional),current.map (·.definition))
  let step := match s with | .live => none | .step .. => some (executable r s key)
  NativeLookupSource.resolve (NativeLookupSource.get false (NativeLookupSource.service step snapshot) none) false

theorem native_dispatch_eq (r : Registry) (s : Selection) (key : String) :
    dispatch r s key = executable r s key := by
  cases s with
  | live =>
    cases h : r.current key with
    | none => simp [dispatch,NativeLookupSource.service,NativeLookupSource.get,NativeLookupSource.resolve,
        executable,ToolScope.executable,h]
    | some reg =>
      cases hc : reg.conditional <;>
        simp [dispatch,NativeLookupSource.service,NativeLookupSource.get,NativeLookupSource.resolve,
          executable,ToolScope.executable,h,hc]
  | step owner closed aborted rows =>
    cases h : executable r (.step owner closed aborted rows) key <;>
      simp [dispatch,NativeLookupSource.service,NativeLookupSource.get,NativeLookupSource.resolve,h]

/-- Read the site at the winning registration's token. A foreign registration
    keeps its own tag even if it reused a name or definition object. -/
def selected (r : Registry) (s : Selection) (key : String) : Option (Identity × Site) := do
  let id ← dispatch r s key
  let token ← id.registration
  let row ← r.log[token]?
  return (id,row.1)

theorem selected_origin (r : Registry) (s : Selection) (key : String) (id : Identity) (site : Site)
    (hit : selected r s key = some (id,site)) :
    ∃ n v layer, r.log[n]? = some (site,.install v) ∧ id = ⟨v.entry.definition,some n⟩ ∧
      v.name = key ∧ v.checks.accepts = true ∧ r.scopeFor v.context = layer ∧
      (layer = some r.actor ∨ layer = none ∨ ∃ p ∈ r.ancestors, layer = some p.1) := by
  obtain ⟨i,issued,rest⟩ := Option.bind_eq_some_iff.mp hit
  rw [native_dispatch_eq] at issued
  obtain ⟨n,tok,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨row,entry,ret⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨m,site',v,layer,atM,ident,name,valid,scope,within⟩ := selected_install _ _ _ _ issued
  cases Option.some.inj ret
  rw [ident] at tok
  cases Option.some.inj tok
  rw [entry] at atM
  cases Option.some.inj atM
  exact ⟨_,v,layer,entry,ident,name,valid,scope,within⟩

theorem fs_factory (r : Registry) (n : Nat) (v : Install)
    (recorded : r.log[n]? = some (.fs,.install v)) :
    ∃ mounted reached binding, Change.fs mounted reached binding ∈ r.changes ∧
      reached v.name = true ∧ v.name ∈ tools WebDefaultAgent.preset r.windows r.profile mounted ∧
      v = install v.name (binding v.name) := by
  obtain ⟨change,inLog,fromChange⟩ := List.mem_flatMap.mp (List.mem_of_getElem? recorded)
  cases change with
  | external update => simp [edits] at fromChange
  | fs mounted reached binding =>
    obtain ⟨k,member,eq⟩ : ∃ k, (k ∈ (tools WebDefaultAgent.preset r.windows r.profile mounted).filter reached) ∧
        (Site.fs,Edit.install (install k (binding k))) = (.fs,Edit.install v) := by
      simpa [edits] using fromChange
    have call := Edit.install.inj (congrArg Prod.snd eq)
    have name : k = v.name := congrArg Install.name call
    obtain ⟨declared,ran⟩ := List.mem_filter.mp member
    exact ⟨mounted,reached,binding,inLog,name ▸ ran,name ▸ declared,name ▸ call.symm⟩

end HarnessSecurity.ImageRegistration
