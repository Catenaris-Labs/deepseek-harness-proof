import RestrictionHistory
import ProjectionBodies
import «EffectOwnerProgram.def»

namespace HarnessSecurity.RestrictionOwner

open RestrictionHistory
abbrev Binding := RestrictionHistory.Binding

structure Handle where
  owner : Nat
  token : Nat
  deriving DecidableEq, Repr

structure State where
  log : List (Nat × Event) := []
  /-- Only direct restriction wrappers, in push order within each fiber. -/
  retained : List Handle := []
  deriving Repr

def live (s : State) := active (s.log.map Prod.snd).reverse

def issued (s : State) (h : Handle) : Prop :=
  ∃ r, s.log[h.token]? = some (h.owner,.request r true) ∧ check r = "accepted"

def sound (s : State) := ∀ h ∈ s.retained, issued s h

def install (s : State) (owner : Nat) (r : Request) (uid unloading setup : Bool) : State :=
  let e := Event.request r (Pure.effectAllows uid unloading && setup)
  let extra := (added s.log.length e).map (fun b => Handle.mk owner b.token)
  ⟨s.log ++ [(owner,e)],s.retained ++ extra.toList⟩

def release (s : State) (h : Handle) : State :=
  ⟨s.log ++ [(h.owner,.dispose h.token)],s.retained.filter (fun k => k.token != h.token)⟩

/-- The clear is synchronous. Invoking or awaiting the captured wrappers is a
    separate operation. While any provider still has dependents, no clear occurs. -/
def capture (s : State) (owner : Nat) (waiting : Array Bool) : State × List Handle :=
  if Pure.unloadWaits waiting then (s,[]) else
    (⟨s.log,s.retained.filter (fun h => h.owner != owner)⟩,
      (s.retained.filter (fun h => h.owner == owner)).reverse)

def applyChild (s : State) (owner scope : Nat) (known : List String) (f : Option ToolScope.Filter)
    (uid unloading setup : Bool) :=
  if Pure.childAddsMask f.isSome then
    f.elim s (fun mask => install s owner ⟨some scope,mask,known⟩ uid unloading setup)
  else s

theorem generated_methods (uid unloading present : Bool) (waiting : Array Bool) :
    effectAllows uid unloading = some (Pure.effectAllows uid unloading) ∧
    unloadWaits waiting = some (Pure.unloadWaits waiting) ∧
    childAddsMask present = some (Pure.childAddsMask present) := ⟨rfl,rfl,rfl⟩

theorem waits_iff (waiting : Array Bool) : Pure.unloadWaits waiting = true ↔ true ∈ waiting := by
  simp [Pure.unloadWaits,Array.any_eq_true,Array.mem_iff_getElem]

theorem projected_waits_iff (waiting : Array Bool) :
    (ProjectedBodies.unloadWaits (.value waiting)).checked = some true ↔
      (ProjectedBodies.unloadWaits (.value waiting)).admissible = true ∧ true ∈ waiting := by
  rw [Projection.checked_iff, ProjectedBodies.unloadWaits_correct]
  exact and_congr_right fun _ => waits_iff waiting

/-- A positive result from the checked dependency scan preserves the restriction
    state and releases no cleanup handles, for every owner and initial state. -/
theorem projected_wait_preserves_state (s : State) (owner : Nat) (waiting : Array Bool)
    (wait : (ProjectedBodies.unloadWaits (.value waiting)).checked = some true) :
    capture s owner waiting = (s, []) := by
  have dependent := ((projected_waits_iff waiting).mp wait).2
  simp [capture, (waits_iff waiting).mpr dependent]

theorem empty_sound : sound {} := by simp [sound]

private theorem extend_issued (s t : State) (xs : List (Nat × Event)) (log : t.log = s.log ++ xs)
    (h : Handle) (old : issued s h) : issued t h := by
  obtain ⟨r,atIndex,accepted⟩ := old
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp atIndex
  exact ⟨r,by rwa [log,List.getElem?_append_left lt],accepted⟩

theorem install_sound (s : State) (owner : Nat) (r : Request) (uid unloading setup : Bool)
    (old : sound s) : sound (install s owner r uid unloading setup) := by
  intro h member
  let e := Event.request r (Pure.effectAllows uid unloading && setup)
  change h ∈ s.retained ++ ((added s.log.length e).map (fun b => Handle.mk owner b.token)).toList at member
  rcases List.mem_append.mp member with prior | fresh
  · exact extend_issued s _ [(owner,e)] rfl h (old h prior)
  · cases hAdded : added s.log.length e with
    | none => simp [hAdded] at fresh
    | some b =>
      obtain ⟨req,eq,_,index,_,valid⟩ := append_evidence _ _ _ hAdded
      simp [hAdded] at fresh
      subst h
      refine ⟨req,?_,valid⟩
      change (s.log ++ [(owner,e)])[b.token]? = _
      rw [eq,index,List.getElem?_append_right (Nat.le_refl _)]
      simp

theorem release_sound (s : State) (h : Handle) (old : sound s) : sound (release s h) := by
  intro k member
  exact extend_issued s _ [(h.owner,.dispose h.token)] rfl k (old k (List.mem_filter.mp member).1)

theorem capture_log (s : State) (owner : Nat) (waiting : Array Bool) :
    (capture s owner waiting).1.log = s.log := by unfold capture; split <;> rfl

theorem capture_live (s : State) (owner : Nat) (waiting : Array Bool) :
    live (capture s owner waiting).1 = live s := by simp only [live,capture_log]

theorem capture_iff (s : State) (owner : Nat) (waiting : Array Bool) (h : Handle) :
    h ∈ (capture s owner waiting).2 ↔ true ∉ waiting ∧ h ∈ s.retained ∧ h.owner = owner := by
  by_cases w : Pure.unloadWaits waiting = true
  · simp [capture,w,(waits_iff _).mp w]
  · have absent := mt (waits_iff _).mpr w
    simp [capture,w,absent]

theorem capture_sound (s : State) (owner : Nat) (waiting : Array Bool) (old : sound s) :
    sound (capture s owner waiting).1 := by
  intro k member
  apply extend_issued s _ [] (by simp [capture_log]) k
  apply old k
  unfold capture at member
  split at member
  · exact member
  · exact (List.mem_filter.mp member).1

inductive Op where
  | add (owner : Nat) (r : Request) (uid unloading setup : Bool)
  | fire (h : Handle)
  | collect (owner : Nat) (waiting : Array Bool)

def advance (s : State) : Op → State
  | .add owner r uid unloading setup => install s owner r uid unloading setup
  | .fire h => release s h
  | .collect owner waiting => (capture s owner waiting).1

theorem history_sound (ops : List Op) (s : State) (prior : sound s) : sound (ops.foldl advance s) := by
  induction ops generalizing s with
  | nil => exact prior
  | cons op ops ih =>
    apply ih
    cases op with
    | add => exact install_sound _ _ _ _ _ _ prior
    | fire => exact release_sound _ _ prior
    | collect => exact capture_sound _ _ _ prior

theorem captured_origin (ops : List Op) (owner : Nat) (waiting : Array Bool) (h : Handle)
    (captured : h ∈ (capture (ops.foldl advance {}) owner waiting).2) :
    h.owner = owner ∧ true ∉ waiting ∧
    ∃ r, (ops.foldl advance {}).log[h.token]? = some (owner,.request r true) ∧ check r = "accepted" := by
  obtain ⟨ready,retained,id⟩ := (capture_iff ..).mp captured
  exact ⟨id,ready,id ▸ history_sound ops {} empty_sound h retained⟩

theorem child_install (s : State) (owner scope : Nat) (known : List String) (f : ToolScope.Filter)
    (ok : check ⟨some scope,f,known⟩ = "accepted") :
    (applyChild s owner scope known (some f) true false true).retained =
      s.retained ++ [⟨owner,s.log.length⟩] ∧
    live (applyChild s owner scope known (some f) true false true) =
      live s ++ [⟨s.log.length,scope,f⟩] := by
  simp [applyChild,Pure.childAddsMask,install,Pure.effectAllows,added,live,active,step,keeps,ok]

theorem release_live (s : State) (h : Handle) :
    live (release s h) = (live s).filter (fun b => b.token != h.token) := by
  simp [live,release,active,step,added,keeps]

/-- Arbitrary completed subset/order. Other effects may interleave between the
    capture and the beginning of this batch; use its actual initial state. -/
theorem release_batch (hs : List Handle) (s : State) :
    live (hs.foldl release s) = (live s).filter (fun b => !(hs.map Handle.token).contains b.token) := by
  induction hs generalizing s with
  | nil => simp
  | cons h hs ih =>
    rw [List.foldl_cons,ih,release_live,List.filter_filter]
    apply List.filter_congr
    intro b _
    by_cases eq : b.token = h.token <;> simp [eq,Bool.and_comm]

private theorem historical_mask (s : State) (b : Binding) (atNow : b ∈ live s) :
    ∃ r, (s.log.map Prod.snd)[b.token]? = some (.request r true) ∧
      r.scope = some b.scope ∧ b.filter = r.filter := by
  obtain ⟨later,e,earlier,eq,created,_⟩ := (binding_origin _ b).mp atNow
  obtain ⟨r,actual,scope,index,mask,_⟩ := append_evidence _ _ _ created
  have forward := congrArg List.reverse eq
  simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons] at forward
  refine ⟨r,?_,scope,mask⟩
  rw [forward,index,actual,List.append_assoc,List.getElem?_append_right (by simp)]
  simp

private theorem notCaptured (hs : List Handle) (token : Nat) (absent : token ∉ hs.map Handle.token) :
    (!(hs.map Handle.token).contains token) = true := by
  cases h : (hs.map Handle.token).contains token with
  | false => rfl
  | true => exact (absent (List.contains_iff_mem.mp h)).elim

theorem late_install_survives (ops : List Op) (owner : Nat) (waiting : Array Bool) (hs : List Handle)
    (onlyCaptured : ∀ h ∈ hs, h ∈ (capture (ops.foldl advance {}) owner waiting).2)
    (current : State) (b : Binding) (present : b ∈ live current)
    (late : (ops.foldl advance {}).log.length ≤ b.token) : b ∈ live (hs.foldl release current) := by
  rw [release_batch,List.mem_filter]
  refine ⟨present,?_⟩
  have absent : b.token ∉ hs.map Handle.token := by
    intro removed
    obtain ⟨h,member,eq⟩ := List.mem_map.mp removed
    obtain ⟨_,_,req,origin,_⟩ := captured_origin ops owner waiting h (onlyCaptured h member)
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp origin
    omega
  exact notCaptured hs b.token absent

theorem foreign_binding_survives (ops : List Op) (owner other : Nat) (different : other ≠ owner)
    (waiting : Array Bool) (hs : List Handle)
    (onlyCaptured : ∀ h ∈ hs, h ∈ (capture (ops.foldl advance {}) owner waiting).2)
    (current : State) (b : Binding) (present : b ∈ live current) (req : Request)
    (birth : (ops.foldl advance {}).log[b.token]? = some (other,.request req true)) :
    b ∈ live (hs.foldl release current) := by
  rw [release_batch,List.mem_filter]
  refine ⟨present,notCaptured hs b.token ?_⟩
  rintro removed
  obtain ⟨h,member,id⟩ := List.mem_map.mp removed
  obtain ⟨_,_,r,origin,_⟩ := captured_origin ops owner waiting h (onlyCaptured h member)
  rw [id,birth] at origin
  exact different (congrArg Prod.fst (Option.some.inj origin))

/-- If tearing down one fiber restores an inherited definition, a completed
    wrapper from its capture was an accepted registration by that exact fiber.
    The comparison holds registration identities and the scope chain fixed. -/
theorem unload_restores_owned (ops : List Op) (owner : Nat) (waiting : Array Bool)
    (hs : List Handle) (onlyCaptured : ∀ h ∈ hs, h ∈ (capture (ops.foldl advance {}) owner waiting).2)
    (current : State) (intervening : List (Nat × Event))
    (extendsLog : current.log = (ops.foldl advance {}).log ++ intervening) (key : String) (g : Option (ToolScope.Registration α))
    (a : List (Nat × Option (ToolScope.Registration α))) (o : Nat × Option (ToolScope.Registration α))
    (r : ToolScope.Registration α) (before : view (live current) key g a o ≠ some r)
    (after : view (live (hs.foldl release current)) key g a o = some r) :
    ∃ h ∈ hs, h.owner = owner ∧
      ∃ req scope, (ops.foldl advance {}).log[h.token]? = some (owner,.request req true) ∧
        check req = "accepted" ∧ req.scope = some scope ∧ scope ∈ (a ++ [o]).map Prod.fst ∧
        ToolScope.permits req.filter key = false := by
  rw [release_batch,view_iff] at after
  have was := fun H => before ((view_iff ..).mpr H)
  rcases after with own | ⟨own,nearest,passes⟩
  · exact (was (Or.inl own)).elim
  · by_contra! missing
    apply was
    refine Or.inr ⟨own,nearest,?_⟩
    intro b member path
    by_cases removed : b.token ∈ hs.map Handle.token
    · obtain ⟨h,inBatch,id⟩ := List.mem_map.mp removed
      obtain ⟨byOwner,_,req,origin,valid⟩ := captured_origin ops owner waiting h (onlyCaptured h inBatch)
      obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp origin
      obtain ⟨other,hist,scope,mask⟩ := historical_mask current b member
      rw [List.getElem?_map,← id,extendsLog,List.getElem?_append_left lt,origin] at hist
      have same : req = other := by simpa using hist
      subst other
      rw [mask]
      simpa using missing h inBatch byOwner req b.scope origin valid scope path
    · exact passes b (List.mem_filter.mpr ⟨member,notCaptured hs b.token removed⟩) path

end HarnessSecurity.RestrictionOwner
