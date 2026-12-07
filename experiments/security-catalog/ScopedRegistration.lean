import DelegationPreset
import «ScopedRegistrationProgram.types»

namespace HarnessSecurity.ScopedRegistration
open DelegationPreset

/-- Inputs observed by register before the layer insertion. The schema checker
    and any property read may throw. An incomplete validation produces no insertion. -/
structure Validation where
  ownerLive : Bool := true
  unloading : Bool := false
  readsComplete : Bool := true
  absent : Bool := false
  object : Bool := true
  render : Bool := true
  hasMeta : Bool := false
  metaCallable : Bool := false
  schema : Bool := true
  timed : Bool := false
  finite : Bool := true
  positive : Bool := true
  deriving DecidableEq, Repr

def Validation.accepts (v : Validation) :=
  v.ownerLive && !v.unloading && v.readsComplete && !Pure.srBadOutput v.absent v.object v.render v.hasMeta v.metaCallable && v.schema &&
    !Pure.srBadTimeout v.timed v.finite v.positive

structure Install where
  context : Nat
  name : String
  entry : ToolScope.Registration Nat
  checks : Validation
  deriving DecidableEq, Repr

inductive Edit | install (v : Install) | undo (token : Nat) deriving DecidableEq, Repr

structure Slot where
  token : Nat
  call : Install
  deriving DecidableEq, Repr

/-- Projection onto one scope/name pair. A successful insertion's trace
    position identifies its disposer, even if the definition object is reused. -/
def modify (scopeFor : Nat → Option Nat) (scope : Option Nat) (key : String) (index : Nat) (old : Option Slot) : Edit → Option Slot
  | .install v =>
    if old.isNone && v.checks.accepts && scopeFor v.context == scope && v.name == key && !Pure.srReserved key then some ⟨index,v⟩ else old
  | .undo token => old.filter (fun r => r.token != token)

theorem install_at_empty_iff (scopeFor : Nat → Option Nat) (scope : Option Nat) (key : String)
    (index : Nat) (v : Install) :
    modify scopeFor scope key index none (.install v) = some ⟨index,v⟩ ↔
    v.checks.ownerLive = true ∧ v.checks.unloading = false ∧ v.checks.readsComplete = true ∧
    v.checks.absent = false ∧ v.checks.object = true ∧ v.checks.render = true ∧
    (v.checks.hasMeta = false ∨ v.checks.metaCallable = true) ∧ v.checks.schema = true ∧
    (v.checks.timed = false ∨ (v.checks.finite = true ∧ v.checks.positive = true)) ∧
    scopeFor v.context = scope ∧ v.name = key ∧ key ≠ "run_code" := by
  simp [modify,Validation.accepts,Pure.srBadOutput,Pure.srBadTimeout,Pure.srReserved]

def localSlot (scopeFor : Nat → Option Nat) (scope : Option Nat) (key : String) (index : Nat) (old : Option Slot) : List Edit → Option Slot
  | [] => old
  | e::es => localSlot scopeFor scope key (index+1) (modify scopeFor scope key index old e) es

theorem registration_history (scopeFor : Nat → Option Nat) (scope : Option Nat) (key : String) (base : Nat) (old : Option Slot)
    (edits : List Edit) (s : Slot) (seen : localSlot scopeFor scope key base old edits = some s) :
    old = some s ∨ ∃ i, edits[i]? = some (.install s.call) ∧ s.token = base+i ∧
      scopeFor s.call.context = scope ∧ s.call.name = key ∧ s.call.checks.accepts = true ∧ key ≠ "run_code" := by
  induction edits generalizing base old with
  | nil => exact .inl seen
  | cons e es ih =>
    rcases ih (base+1) (modify scopeFor scope key base old e) seen with now | ⟨i,atIndex,token,h⟩
    · cases e with
      | undo t =>
        cases old with
        | none => simp [modify] at now
        | some v =>
          simp [modify,Option.filter] at now
          exact .inl (congrArg some now.2)
      | install v =>
        simp only [modify] at now
        split at now
        next gate =>
          have eq := Option.some.inj now
          subst s
          simp [Pure.srReserved] at gate
          exact .inr ⟨0,by simp,by simp,by grind,by grind,by grind,by grind⟩
        next => exact .inl now
    · exact .inr ⟨i+1,by simpa using atIndex,by omega,h⟩

theorem stock_body_with_registrations (group tool : String) (input : Input) (c : Checks) (parentGen : Option Nat)
    (present : Nat → Bool) (already hasScope : Bool) (key : String) (scope : Nat)
    (global : Option (ToolScope.Registration Nat)) (layers : Nat → List (ToolScope.Layer Nat))
    (filters : List ToolScope.Filter) (scopeFor : Nat → Option Nat) (edits : List Edit) (body : Nat) :
    let current := localSlot scopeFor (some scope) key 0 none edits
    let own : ToolScope.Layer Nat := ⟨current.map (fun x=>x.call.entry),filters⟩
    stockBody group tool input c parentGen present already hasScope key global layers own = some body →
    input = .omitted ∧ c.liveParent = some c.parent ∧ c.atPrepare = some c.selectedProvider ∧ ∃ g,
      parentGen = some g ∧ present g = true ∧
      ((∃ i v, edits[i]? = some (.install v) ∧ current = some ⟨i,v⟩ ∧
        scopeFor v.context = some scope ∧ v.name = key ∧ v.checks.accepts = true ∧ v.entry = ⟨body,false⟩) ∨
       (current = none ∧ ToolScope.nearest global (layers g) = some ⟨body,false⟩ ∧
         ToolScope.passes key (layers g) = true ∧ filters.all (ToolScope.permits · key) = true)) := by
  dsimp only
  intro run
  obtain ⟨omitted,live,provider,g,origin,held,reg,definition,condition,source⟩ := default_body_origin _ _ _ _ _ _ _ _ _ _ _ _ _ run
  have exactReg : reg = ⟨body,false⟩ := by cases reg; congr
  subst reg
  refine ⟨omitted,live,provider,g,origin,held,?_⟩
  rcases source with own | ⟨missing,parent,pass,permitted⟩
  · left
    cases h : localSlot scopeFor (some scope) key 0 none edits with
    | none => simp [h] at own
    | some slot =>
      obtain old | ⟨i,hit,token,scopeEq,nameEq,valid,_⟩ := registration_history _ _ _ _ _ _ _ h
      · contradiction
      · cases slot with
        | mk t v =>
          simp at token; subst t
          exact ⟨i,v,hit,rfl,scopeEq,nameEq,valid,by simpa [h] using own⟩
  · exact .inr ⟨by simpa using missing,parent,pass,permitted⟩


/-- After removal, no edit at a later position can recreate that registration
    identity, even by reusing the identical definition object. -/
theorem revoked_stays_absent (scopeFor : Nat → Option Nat) (scope : Option Nat) (key : String)
    (nextIndex : Nat) (prior : Slot) (older : prior.token < nextIndex) (tail : List Edit) :
    ∀ s, localSlot scopeFor scope key nextIndex (modify scopeFor scope key nextIndex (some prior) (.undo prior.token)) tail = some s →
      s.token ≠ prior.token := by
  intro s final
  simp [modify,Option.filter] at final
  obtain old | ⟨i,_,token,_⟩ := registration_history _ _ _ _ _ _ _ final
  · contradiction
  · omega

def slotId (s : Slot) : StepAdmission.Identity := ⟨s.call.entry.definition,some s.token⟩

/-- Execution through an acquired step, for a name currently supplied by
    the child's own layer. The two views use the same registration object. -/
theorem child_step_local_origin (scopeFor : Nat → Option Nat) (child : Nat) (key : String)
    (edits : List Edit) (slot : Slot) (owned : localSlot scopeFor (some child) key 0 none edits = some slot)
    (closed aborted : Bool) (reader : Nat) (now : String → Option StepAdmission.Identity)
    (lookup : now key = some (slotId slot)) (rows admitted : List StepAdmission.Candidate)
    (ready : StepAdmission.resolve aborted rows = some admitted) (c : StepAdmission.Candidate)
    (named : c.name = key) (used : c ∈ StepAdmission.view closed child reader now admitted) :
    reader = child ∧ closed = false ∧ c ∈ rows ∧ StepAdmission.enabled c = some true ∧
    ∃ i, edits[i]? = some (.install slot.call) ∧ scopeFor slot.call.context = some child ∧
      slot.call.name = key ∧ slot.call.checks.accepts = true ∧
      c.identity = ⟨slot.call.entry.definition,some i⟩ := by
  obtain ⟨openStep,scopeEq,input,enabled,current⟩ := (StepAdmission.usable_iff _ _ _ _ _ _ _ ready _).mp used
  rw [named,lookup] at current
  obtain old | ⟨i,hit,token,scope,name,valid,_⟩ := registration_history _ _ _ _ _ _ _ owned
  · contradiction
  · exact ⟨scopeEq,openStep,input,enabled,i,hit,scope,name,valid,by simpa [slotId,token] using (Option.some.inj current).symm⟩

/-- The entry contributed by this exact context scope in the current
    registration history. Global contributions use the untagged scope. -/
def entryAt (scopeFor : Nat → Option Nat) (edits : List Edit) (scope : Option Nat) (name : String) :=
  (localSlot scopeFor scope name 0 none edits).map fun s => ToolScope.Registration.mk (slotId s) s.call.entry.conditional

abbrev Chain := List (Nat × List ToolScope.Filter)

def lookup (scopeFor : Nat → Option Nat) (edits : List Edit) (ancestors : Chain) (child : Nat)
    (filters : List ToolScope.Filter) (name : String) :=
  let atKey := fun scope => entryAt scopeFor edits scope name
  let layers := ancestors.map fun (k,fs) => ToolScope.Layer.mk (atKey (some k)) fs
  ToolScope.visible name (atKey none) layers ⟨atKey (some child),filters⟩

private theorem nearest_member (global : Option (ToolScope.Registration α)) (layers : List (ToolScope.Layer α))
    (r : ToolScope.Registration α) (seen : ToolScope.nearest global layers = some r) :
    global = some r ∨ ∃ l ∈ layers, l.entry = some r := by
  induction layers generalizing global with
  | nil => exact .inl seen
  | cons l ls ih =>
    obtain old | ⟨x,mem,hit⟩ := ih (l.entry.or global) seen
    · cases h : l.entry with
      | none => exact .inl (by simpa [h] using old)
      | some x => exact .inr ⟨l,by simp,by simpa [h] using old⟩
    · exact .inr ⟨x,List.mem_cons_of_mem _ mem,hit⟩

/-- Recover the layer supplying the actual registration, across local shadowing,
    inherited filters, ancestors and global registrations. -/
theorem lookup_member (scopeFor : Nat → Option Nat) (edits : List Edit)
    (chain : Chain) (child : Nat) (filters : List ToolScope.Filter) (key : String)
    (r : ToolScope.Registration StepAdmission.Identity) (seen : lookup scopeFor edits chain child filters key = some r) :
    ∃ whereAt, (whereAt = some child ∨ whereAt = none ∨ ∃ item ∈ chain, whereAt = some item.1) ∧
      entryAt scopeFor edits whereAt key = some r := by
  obtain own | ⟨_,inh,_,_⟩ := (ToolScope.shared_generation_source _ _ _ _ _).mp seen
  · exact ⟨some child,.inl rfl,own⟩
  · obtain global | ⟨l,mem,hit⟩ := nearest_member _ _ _ inh
    · exact ⟨none,.inr (.inl rfl),global⟩
    · obtain ⟨item,h,rfl⟩ := List.mem_map.mp mem
      exact ⟨some item.1,.inr (.inr ⟨item,h,rfl⟩),hit⟩

/-- Combine the stock selection, parent revision, exact tool lookup from
    registration history and the acquired step's identity check. The caller
    supplies the live scope chain and its filters at lookup time. -/
theorem stock_acquired_registration (group tool : String) (input : DelegationPreset.Input)
    (checks : DelegationPreset.Checks) (selection : stock group tool input checks = some .inherit)
    (parentGen : Option Nat) (present : Nat → Bool) (bound hasScope : Bool) (g child : Nat)
    (edge : joinParent parentGen present bound hasScope = some g)
    (scopeFor : Nat → Option Nat) (edits : List Edit) (chain : Nat → Chain) (filters : List ToolScope.Filter)
    (closed aborted : Bool) (reader : Nat) (rows admitted : List StepAdmission.Candidate) (c : StepAdmission.Candidate)
    (ready : StepAdmission.resolve aborted rows = some admitted)
    (used : c ∈ StepAdmission.view closed child reader
      (fun key => (lookup scopeFor edits (chain g) child filters key).map (·.definition)) admitted) :
    input = .omitted ∧ parentGen = some g ∧ present g = true ∧ checks.liveParent = some checks.parent ∧
    checks.atPrepare = some checks.selectedProvider ∧ reader = child ∧ closed = false ∧
    c ∈ rows ∧ StepAdmission.enabled c = some true ∧ ∃ i v, edits[i]? = some (.install v) ∧
      v.name = c.name ∧ v.checks.accepts = true ∧ c.identity = ⟨v.entry.definition,some i⟩ ∧
      (scopeFor v.context = some child ∨ scopeFor v.context = none ∨
        ∃ item ∈ chain g, scopeFor v.context = some item.1) := by
  obtain ⟨inputOk,_,live,provider⟩ := stock_only_inherits _ _ _ _ _ selection
  obtain ⟨generation,retained,_,_⟩ := (joined_exact ..).mp edge
  obtain ⟨openStep,owner,original,enabled,current⟩ := (StepAdmission.usable_iff _ _ _ _ _ _ _ ready _).mp used
  cases seen : lookup scopeFor edits (chain g) child filters c.name with
  | none => simp [seen] at current
  | some r =>
    have same : r.definition = c.identity := by simpa [seen] using current
    obtain ⟨atScope,member,hit⟩ := lookup_member _ _ _ _ _ _ _ seen
    cases h : localSlot scopeFor atScope c.name 0 none edits with
    | none => simp [entryAt,h] at hit
    | some slot =>
      have exactId : slotId slot = c.identity := by
        have eq : ToolScope.Registration.mk (slotId slot) slot.call.entry.conditional = r := by simpa [entryAt,h] using hit
        exact (congrArg ToolScope.Registration.definition eq).trans same
      obtain old | ⟨i,install,token,scope,name,valid,_⟩ := registration_history _ _ _ _ _ _ _ h
      · contradiction
      · exact ⟨inputOk,generation,retained,live,provider,owner,openStep,original,enabled,i,slot.call,install,name,valid,
          by simpa [slotId,token] using exactId.symm,by simpa [scope] using member⟩

private theorem local_append (scopeFor : Nat → Option Nat) (scope : Option Nat) (name : String)
    (start : Nat) (old : Option Slot) (pre tail : List Edit) :
    localSlot scopeFor scope name start old (pre ++ tail) =
      localSlot scopeFor scope name (start + pre.length) (localSlot scopeFor scope name start old pre) tail := by
  induction pre generalizing start old with
  | nil => rfl
  | cons e es ih =>
    have step := ih (start+1) (modify scopeFor scope name start old e)
    simpa only [List.cons_append,List.length_cons,localSlot,show start+(es.length+1)=(start+1)+es.length by omega] using step

private theorem after_undo (scopeFor : Nat → Option Nat) (scope : Option Nat) (name : String)
    (pre post : List Edit) (token : Nat) (past : token ≤ pre.length) (s : Slot)
    (found : localSlot scopeFor scope name 0 none (pre ++ .undo token :: post) = some s) : s.token ≠ token := by
  rw [local_append] at found
  simp only [Nat.zero_add,localSlot] at found
  obtain old | ⟨i,_,fresh,_⟩ := registration_history _ _ _ _ _ _ _ found
  · cases prior : localSlot scopeFor scope name 0 none pre with
    | none => simp [modify,prior] at old
    | some v =>
      simp [modify,prior,Option.filter] at old
      exact old.2 ▸ old.1
  · omega

/-- Revocation is permanent for an already acquired step, even if subsequent
    lookup falls back to a different layer or the same definition returns. -/
theorem old_step_cannot_reacquire (scopeFor : Nat → Option Nat) (chain : Chain) (child : Nat)
    (filters : List ToolScope.Filter) (pre post : List Edit) (token : Nat) (past : token ≤ pre.length)
    (closed aborted : Bool) (reader : Nat) (rows admitted : List StepAdmission.Candidate) (c : StepAdmission.Candidate)
    (ready : StepAdmission.resolve aborted rows = some admitted) (captured : c.identity.registration = some token) :
    c ∉ StepAdmission.view closed child reader
      (fun key => (lookup scopeFor (pre ++ .undo token :: post) chain child filters key).map (·.definition)) admitted := by
  intro used
  obtain ⟨_,_,_,_,hit⟩ := (StepAdmission.usable_iff _ _ _ _ _ _ _ ready _).mp used
  cases found : lookup scopeFor (pre ++ .undo token :: post) chain child filters c.name with
  | none => simp [found] at hit
  | some r =>
    have idEq : r.definition = c.identity := by simpa [found] using hit
    obtain ⟨scope,_,entry⟩ := lookup_member _ _ _ _ _ _ _ found
    cases h : localSlot scopeFor scope c.name 0 none (pre ++ .undo token :: post) with
    | none => simp [entryAt,h] at entry
    | some slot =>
      have regEq : ToolScope.Registration.mk (slotId slot) slot.call.entry.conditional = r := by simpa [entryAt,h] using entry
      have same := congrArg StepAdmission.Identity.registration ((congrArg ToolScope.Registration.definition regEq).trans idEq)
      exact after_undo _ _ _ _ _ _ past _ h (by simpa [slotId,captured] using same)

end HarnessSecurity.ScopedRegistration
