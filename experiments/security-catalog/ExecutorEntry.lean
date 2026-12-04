import Approval
import «ExecutorEntryProgram.types»

namespace HarnessSecurity.ExecutorEntry
open Pure

/-- Return the first repeated ID, at the same iteration as the source Set. -/
def repeated (seen : List String) : List String → Option String
  | [] => none
  | id::ids => if exRepeated (seen.contains id) then some id else repeated (id::seen) ids

def duplicate (ids : List String) :=
  if exShortBatch ids.length then none else repeated [] ids

private theorem repeated_none (ids seen : List String) :
    repeated seen ids = none ↔ ids.Nodup ∧ ∀ id ∈ ids, id ∉ seen := by
  induction ids generalizing seen with
  | nil => simp [repeated]
  | cons id rest ih =>
    by_cases old : id ∈ seen
    · simp [repeated,exRepeated,old]
    · simp [repeated,exRepeated,old,ih,List.nodup_cons]
      grind

theorem batch_ids_unique (ids : List String) : duplicate ids = none ↔ ids.Nodup := by
  cases ids with
  | nil => decide
  | cons a rest =>
    cases rest with
    | nil => simp [duplicate,exShortBatch]
    | cons b bs =>
      have long : exShortBatch (a::b::bs).length = false := by
        simp [exShortBatch]
        omega
      unfold duplicate
      rw [long]
      simpa using repeated_none (a::b::bs) []

inductive Provider | native | ptc deriving BEq, DecidableEq, Repr
structure Instance where
  kind : Provider
  id : Nat
  deriving BEq, DecidableEq, Repr
structure Registration where
  generation : Nat
  installed : Option Instance
  deriving BEq, DecidableEq, Repr

abbrev Scope := Option Nat
abbrev Registry := Scope → Option Registration
def empty : Registry := fun _ => none
inductive Change
  | install (scope : Scope) (value : Instance)
  | dispose (scope : Scope) (generation : Nat)
  deriving Repr

def put (r : Registry) (k : Scope) (v : Registration) : Registry :=
  fun x => if x = k then some v else r x

/-- The time index identifies the newly allocated record. A disposer mutates
    that record's executor, even if another record has since replaced it. -/
def step (r : Registry) (time : Nat) : Change → Registry
  | .install k p => if ((r k).bind Registration.installed).isSome then r else put r k ⟨time,some p⟩
  | .dispose k g => match r k with
    | some old => if old.generation = g then put r k {old with installed := none} else r
    | none => r

def history : List Change → Nat → Registry → Registry
  | [],_,r => r
  | e::es,t,r => history es (t+1) (step r t e)

def nearest (r : Registry) : List Nat → Option Registration
  | [] => r none
  | k::ks => match r (some k) with
    | none => nearest r ks
    | some record => some record

def selected (r : Registry) (path : List Nat) := (nearest r path).bind Registration.installed

theorem first_registration (r : Registry) (before after : List Nat) (k : Nat) (rec_ : Registration)
    (emptyPrefix : ∀ x ∈ before, r (some x) = none) (record : r (some k) = some rec_) :
    selected r (before ++ k::after) = rec_.installed := by
  induction before with
  | nil => simp [selected,nearest,record]
  | cons x xs ih =>
    have miss := emptyPrefix x (by simp)
    have tail := ih (fun a h => emptyPrefix a (by simp [h]))
    simpa [selected,nearest,miss] using tail

theorem unloaded_blocks_fallback (r : Registry) (k gen now : Nat) (before after : List Nat) (old : Registration)
    (record : r (some k) = some old) (same : old.generation = gen)
    (emptyPrefix : ∀ x ∈ before, r (some x) = none) :
    selected (step r now (.dispose (some k) gen)) (before ++ k::after) = none := by
  apply first_registration _ _ _ _ ⟨gen,none⟩
  · intro x hx
    have miss := emptyPrefix x hx
    have ne : x ≠ k := by intro eq; subst x; simp_all
    simp [step,record,same,put,ne,miss]
  · cases old
    simp_all [step,put]

theorem stale_disposer (r : Registry) (k : Scope) (time oldGen : Nat) (curr : Registration)
    (live : r k = some curr) (different : curr.generation ≠ oldGen) :
    step r time (.dispose k oldGen) = r := by simp [step,live,different]

private theorem installed_origin (r : Registry) (time : Nat) (changes : List Change)
    (scope : Scope) (found : Registration) (p : Instance)
    (atEnd : history changes time r scope = some found) (live : found.installed = some p) :
    r scope = some found ∨ Change.install scope p ∈ changes := by
  induction changes generalizing r time with
  | nil => exact Or.inl atEnd
  | cons event rest ih =>
    rcases ih _ _ atEnd with h | h
    · cases event with
      | install k v =>
        by_cases eq : scope = k
        · subst scope
          simp only [step] at h
          split at h
          · exact Or.inl h
          · simp only [put,ite_true,Option.some.injEq] at h
            subst found
            cases live
            simp
        · have unchanged : step r time (.install k v) scope = r scope := by
            simp only [step]
            split <;> simp [put,eq]
          exact Or.inl (unchanged ▸ h)
      | dispose k g =>
        cases record : r k with
        | none => exact Or.inl (by simpa [step,record] using h)
        | some current =>
          by_cases valid : current.generation = g
          · by_cases eq : scope = k
            · subst scope
              simp [step,record,valid,put] at h
              subst found
              contradiction
            · exact Or.inl (by simpa [step,record,valid,put,eq] using h)
          · exact Or.inl (by simpa [step,record,valid] using h)
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem selected_has_install (changes : List Change) (path : List Nat) (p : Instance)
    (chose : selected (history changes 0 empty) path = some p) :
    ∃ scope, (scope = none ∨ ∃ k ∈ path, scope = some k) ∧ Change.install scope p ∈ changes := by
  let r := history changes 0 empty
  change (nearest r path).bind Registration.installed = some p at chose
  induction path with
  | nil =>
    cases h : r none with
    | none => simp [nearest,h] at chose
    | some v =>
      have live : v.installed = some p := by simpa [nearest,h] using chose
      exact ⟨none,Or.inl rfl,(installed_origin empty 0 changes none v p h live).resolve_left (by simp [empty])⟩
  | cons k ks ih =>
    cases h : r (some k) with
    | some v =>
      have live : v.installed = some p := by simpa [nearest,h] using chose
      exact ⟨some k,Or.inr ⟨k,by simp,rfl⟩,(installed_origin empty 0 changes _ v p h live).resolve_left (by simp [empty])⟩
    | none =>
      obtain ⟨scope,src,why⟩ := ih (by simpa [nearest,h] using chose)
      refine ⟨scope,?_,why⟩
      rcases src with a | ⟨x,hx,eq⟩
      · exact Or.inl a
      · exact Or.inr ⟨x,by simp [hx],eq⟩

structure Call where
  id : String
  name : String
  deriving Repr, DecidableEq

def entry (r : Registry) (chain : List Nat) (calls : List Call) : Option Instance :=
  if (duplicate (calls.map Call.id)).isSome then none else selected r chain

theorem entry_iff (r : Registry) (chain : List Nat) (calls : List Call) (p : Instance) :
    entry r chain calls = some p ↔ (calls.map Call.id).Nodup ∧ selected r chain = some p := by
  cases h : duplicate (calls.map Call.id) with
  | none => simp [entry,h,(batch_ids_unique _).mp h]
  | some x =>
    have bad : ¬(calls.map Call.id).Nodup := by
      intro clean
      have impossible := (batch_ids_unique _).mpr clean
      rw [h] at impossible
      contradiction
    simp [entry,h,bad]

/-- Observation for the specified position once scheduled, using that call's
    own policy decision, guard, cancellation and wrapper observations. -/
def rootBody (r : Registry) (chain : List Nat) (calls : List Call) (slot : Nat)
    (gate : String) (q : Approval.Question) (s : Approval.Stages) : Option Instance := do
  let p ← entry r chain calls
  let c ← calls[slot]?
  guard (!(decide (p.kind = .ptc) && exPtcReject c.name false))
  guard (Approval.admitsBody gate q s)
  return p

theorem public_body_iff (r : Registry) (chain : List Nat) (calls : List Call) (slot : Nat)
    (p : Instance) (gate : String) (q : Approval.Question) (s : Approval.Stages) :
    rootBody r chain calls slot gate q s = some p ↔
    (calls.map Call.id).Nodup ∧ selected r chain = some p ∧
    (∃ c, calls[slot]? = some c ∧ (p.kind ≠ .ptc ∨ c.name = "run_code")) ∧
    (gate = "allow" ∨ gate = "ask" ∧ Approval.accepted q) ∧ Approval.runnable s := by
  cases e : entry r chain calls with
  | none =>
    have absent := not_congr (entry_iff r chain calls p)
    simp [e] at absent
    simp [rootBody,e]
    tauto
  | some chosen =>
    have admitted := (entry_iff _ _ _ _).mp e
    cases pos : calls[slot]? with
    | none => simp [rootBody,e,pos]
    | some c =>
      by_cases identical : chosen = p
      · subst chosen
        cases ck : p.kind <;> by_cases reserved : c.name = "run_code" <;>
          cases permitted : Approval.admitsBody gate q s <;>
          simp_all [rootBody,exPtcReject,← Approval.tool_body_iff]
      · have different : selected r chain ≠ some p := by simp [admitted.2,identical]
        cases ck : chosen.kind <;> by_cases reserved : c.name = "run_code" <;>
          cases permitted : Approval.admitsBody gate q s <;>
          simp_all [rootBody,exPtcReject]

theorem public_body_has_registration (changes : List Change) (chain : List Nat) (calls : List Call)
    (i : Nat) (p : Instance) (gate : String) (q : Approval.Question) (s : Approval.Stages)
    (entered : rootBody (history changes 0 empty) chain calls i gate q s = some p) :
    ∃ scope, (scope = none ∨ ∃ k ∈ chain, scope = some k) ∧ Change.install scope p ∈ changes :=
  selected_has_install _ _ _ ((public_body_iff ..).mp entered).2.1

/-- Successful stock mounts: one deployment instance and, in the configured
    PTC preset, a distinct instance owned by that preset's scope. -/
def stock (preset : String) (key nativeId ptcId : Nat) :=
  let base := step empty 0 (.install none ⟨.native,nativeId⟩)
  if exProfileKind preset = "ptc" then step base 1 (.install (some key) ⟨.ptc,ptcId⟩) else base

theorem stock_selected (preset : String) (agent key nativeId ptcId : Nat) :
    selected (stock preset key nativeId ptcId) [agent,key] =
      some (if preset = "ptc" then ⟨.ptc,ptcId⟩ else ⟨.native,nativeId⟩) := by
  by_cases isPtc : preset = "ptc" <;> by_cases same : agent = key <;>
    simp [stock,exProfileKind,isPtc,selected,nearest,step,put,empty,same]

theorem stock_body_authorized (preset : String) (agent key nativeId ptcId : Nat) (calls : List Call)
    (i : Nat) (p : Instance) (gate : String) (q : Approval.Question) (s : Approval.Stages)
    (body : rootBody (stock preset key nativeId ptcId) [agent,key] calls i gate q s = some p) :
    (calls.map Call.id).Nodup ∧
    (if preset = "ptc" then (⟨.ptc,ptcId⟩ : Instance) else ⟨.native,nativeId⟩) = p ∧
    (∃ c, calls[i]? = some c ∧ (p.kind ≠ .ptc ∨ c.name = "run_code")) ∧
    (gate = "allow" ∨ gate = "ask" ∧ Approval.accepted q) ∧ Approval.runnable s := by
  simpa only [stock_selected,Option.some.injEq] using (public_body_iff ..).mp body

theorem nested_dispatch_uses_call_gate (kind : String) :
    exNestedDispatch kind = dshDispatch kind := rfl

/-- Once the nested driver starts this subcall, it branches on the result of
    its own preparation. The outer program's grant cannot discharge this test. -/
def nestedBody (gate : String) (q : Approval.Question) (s : Approval.Stages) :=
  let kind := if s.prepareThrew then dshFailure else
    dshPrepare (Approval.effective gate q) s.guardDenied s.cancelledAsk s.cancelledLate
  s.ready && !s.cancelledOnEntry &&
    (exNestedDispatch kind && dshNativeBody s.delegated s.abortedAtBody s.found)

theorem nested_body_iff (gate : String) (q : Approval.Question) (s : Approval.Stages) :
    nestedBody gate q s = true ↔
    (gate = "allow" ∨ gate = "ask" ∧ Approval.accepted q) ∧ Approval.runnable s :=
  Approval.tool_body_iff gate q s

end HarnessSecurity.ExecutorEntry
