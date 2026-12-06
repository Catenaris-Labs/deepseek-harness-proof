import SharedVisibility

namespace HarnessSecurity.NestedCleanup.Shared

private def Held (active : Nat → Prop) (s : World) (id : Nat) :=
  id ∈ s.claimed ∨ ∃ i, active i ∧ Ref.wrapper id ∈ (s.lane i).todo.map Callback.target

private structure Accounting (c : Catalog) (es : List Registration) (root : Nat → Nat)
    (active : Nat → Prop) (s : World) : Prop where
  roots : ∀ i, active i → Held active s (root i)
  groups : ∀ p ∈ s.claimed, c.token p = none → ∀ id, .wrapper id ∈ children (es.map graphEvent) p →
    Held active s id
  leaves : ∀ id ∈ s.claimed, (c.token id).isSome = true → ∃ i, (i,id) ∈ s.log
  actors : ∀ i id, (i,id) ∈ s.log → active i

/-- A normal prefix may wait. Every callback actually dispatched in it
    receives a non-failing outcome, and all dispatches use participating lanes. -/
def Normal (c : Catalog) (es : List Registration) (active : Nat → Prop) (s : World) : List Event → Prop
  | [] => True
  | e::rest =>
    (match e with
    | .run i host => active i ∧ effective (localState s i) (delivery s i host).1 ≠ .fail
    | _ => True) ∧ Normal c es active (step c es s e) rest

def normalTrace (c : Catalog) (es : List Registration) (lanes : List Nat) (s : World) : List Event → Bool
  | [] => true
  | e::rest =>
    (match e with
    | .run i host => decide (i ∈ lanes ∧ effective (localState s i) (delivery s i host).1 ≠ .fail)
    | _ => true) && normalTrace c es lanes (step c es s e) rest

theorem normalTrace_iff (c : Catalog) (es : List Registration) (lanes : List Nat)
    (s : World) (events : List Event) :
    normalTrace c es lanes s events = true ↔ Normal c es (· ∈ lanes) s events := by
  induction events generalizing s with
  | nil => simp [Normal,normalTrace]
  | cons e rest ih => cases e <;> simp [Normal,normalTrace,ih]

private def LocalHeld (s : Run) (id : Nat) := id ∈ s.claimed ∨ Ref.wrapper id ∈ s.pending

private theorem local_account (c : Catalog) (graph : List Setup) (s : Run) (r : Reply) (normal : r ≠ .fail) :
    let out := tick c graph s r
    (∀ id ∈ s.claimed, id ∈ out.claimed) ∧
    (∀ id, LocalHeld s id → LocalHeld out id) ∧
    (∀ p ∈ out.claimed, p ∈ s.claimed ∨
      ((c.token p).isSome = true → p ∈ out.released) ∧
      (c.token p = none → ∀ id, .wrapper id ∈ children graph p → .wrapper id ∈ out.pending)) := by
  dsimp only
  cases phase : s.phase <;> cases queue : s.pending with
  | nil => cases r <;> simp_all [LocalHeld,tick,settle]
  | cons cb tail =>
    cases cb with
    | host => cases r <;> simp_all [LocalHeld,tick,settle]
    | wrapper p =>
      by_cases seen : p ∈ s.claimed <;> cases kind : c.token p <;> cases r <;>
        simp_all [LocalHeld,tick,settle] <;> grind

private theorem account_run (c : Catalog) (es : List Registration) (root : Nat → Nat)
    (active : Nat → Prop) (s : World) (h : Accounting c es root active s) (i : Nat) (host : Reply)
    (actor : active i) (ok : effective (localState s i) (delivery s i host).1 ≠ .fail) :
    Accounting c es root active (step c es s (.run i host)) := by
  let out := dispatch c es (localState s i) (delivery s i host).1
  let next := step c es s (.run i host)
  have eq := dispatch_refines c es (localState s i) (delivery s i host).1
  obtain ⟨older,persist,newClaim⟩ := local_account c (es.map graphEvent) _ _ ok
  rw [←eq] at older persist newClaim
  have keep (id : Nat) (prev : Held active s id) : Held active next id := by
    rcases prev with old | ⟨j,who,queued⟩
    · exact Or.inl (older id old)
    · by_cases same : j = i
      · subst j
        rcases persist id (Or.inr queued) with claim | pending
        · exact Or.inl claim
        · exact Or.inr ⟨i,actor,by simpa [next,step,put,erase] using pending⟩
      · exact Or.inr ⟨j,who,by simpa [next,step,put,same] using queued⟩
  constructor
  · exact fun j hj => keep _ (h.roots j hj)
  · intro p claimed group id child
    rcases newClaim p claimed with old | ⟨_,added⟩
    · exact keep _ (h.groups p old group id child)
    · exact Or.inr ⟨i,actor,by simpa [step,put,erase] using added group id child⟩
  · intro id claimed leaf
    rcases newClaim id claimed with old | ⟨released,_⟩
    · obtain ⟨j,mem⟩ := h.leaves id old leaf
      exact ⟨j,List.mem_append_right _ mem⟩
    · exact ⟨i,List.mem_append_left _ (List.mem_map.mpr ⟨id,released leaf,rfl⟩)⟩
  · intro j id logged
    change (j,id) ∈ out.released.map (i,·) ++ s.log at logged
    rcases List.mem_append.mp logged with now | before
    · obtain ⟨_,_,tag⟩ := List.mem_map.mp now
      have same : i = j := congrArg Prod.fst tag
      exact same ▸ actor
    · exact h.actors j id before

private theorem accounted (c : Catalog) (es : List Registration) (root : Nat → Nat)
    (active : Nat → Prop) (events : List Event) (normal : Normal c es active (initial root) events) :
    Accounting c es root active (execute c es root events) := by
  have fold (s : World) (h : Accounting c es root active s) (ok : Normal c es active s events) :
      Accounting c es root active (events.foldl (step c es) s) := by
    clear normal
    induction events generalizing s with
    | nil => exact h
    | cons e rest ih =>
      apply ih _ _ ok.2
      cases e with
      | run i host => exact account_run c es root active s h i host ok.1.1 ok.1.2
      | publish id => simp only [step]; split <;> exact ⟨h.roots,h.groups,h.leaves,h.actors⟩
      | settleTask id success => simp only [step]; split <;> exact ⟨h.roots,h.groups,h.leaves,h.actors⟩
  exact fold _ ⟨fun i hi => Or.inr ⟨i,hi,by simp [initial,Callback.target]⟩,
    by simp [initial],by simp [initial],by simp [initial]⟩ normal

/-- Once the participating queues have drained without a failure, the release
    set is exactly the union of their reachable restriction wrappers. This
    statement permits suspension and does not assume a particular winner. -/
theorem drained_release_iff (c : Catalog) (es : List Registration) (root : Nat → Nat)
    (active : Nat → Prop) (events : List Event) (normal : Normal c es active (initial root) events)
    (drained : ∀ i, active i → ((execute c es root events).lane i).todo = []) (id : Nat) :
    (∃ i, (i,id) ∈ (execute c es root events).log) ↔
      (c.token id).isSome = true ∧ ∃ i, active i ∧ Reach c (es.map graphEvent) (root i) (.wrapper id) := by
  let s := execute c es root events
  have h := accounted c es root active events normal
  have closed (p : Nat) (held : Held active s p) : p ∈ s.claimed := by
    rcases held with claim | ⟨i,who,member⟩
    · exact claim
    · change Ref.wrapper p ∈ ((execute c es root events).lane i).todo.map Callback.target at member
      simp [drained i who] at member
  constructor
  · rintro ⟨i,mem⟩
    obtain ⟨reach,kind,_⟩ := (schedule_safe c es root events).source i id mem
    exact ⟨kind,i,h.actors i id mem,reach⟩
  · rintro ⟨kind,i,actor,path⟩
    have reached {x : Ref} (route : Reach c (es.map graphEvent) (root i) x) :
        ∀ p, x = .wrapper p → p ∈ s.claimed := by
      induction route with
      | start => intro p tag; cases tag; exact closed _ (h.roots i actor)
      | @follow parent child prev group edge ih =>
        intro p tag
        subst child
        exact closed p (h.groups parent (ih parent rfl) group p ((edge_iff ..).mpr edge))
    exact h.leaves id (reached path id rfl) kind

/-- Reordering successful competing cleanups can change the lane recorded in
    the log, but yields the identical ordered list of surviving tool masks. -/
theorem drained_same_permissions (c : Catalog) (es : List Registration) (root : Nat → Nat)
    (active : Nat → Prop) (xs ys : List Event) (nx : Normal c es active (initial root) xs)
    (ny : Normal c es active (initial root) ys)
    (dx : ∀ i, active i → ((execute c es root xs).lane i).todo = [])
    (dy : ∀ i, active i → ((execute c es root ys).lane i).todo = []) (state : RestrictionOwner.State) :
    RestrictionOwner.live ((undos c (execute c es root xs)).foldl RestrictionOwner.release state) =
    RestrictionOwner.live ((undos c (execute c es root ys)).foldl RestrictionOwner.release state) := by
  have same (t : Nat) : t ∈ (undos c (execute c es root xs)).map RestrictionOwner.Handle.token ↔
      t ∈ (undos c (execute c es root ys)).map RestrictionOwner.Handle.token := by
    rw [undo_tokens,undo_tokens]
    have witness (events : List Event) : (∃ i id, (i,id) ∈ (execute c es root events).log ∧ c.token id = some t) ↔
        ∃ id, c.token id = some t ∧ ∃ i, (i,id) ∈ (execute c es root events).log := by
      constructor
      · rintro ⟨i,id,logged,token⟩; exact ⟨id,token,i,logged⟩
      · rintro ⟨id,token,i,logged⟩; exact ⟨i,id,logged,token⟩
    simp only [witness,drained_release_iff c es root active xs nx dx,drained_release_iff c es root active ys ny dy]
  rw [RestrictionOwner.release_batch,RestrictionOwner.release_batch]
  apply List.filter_congr
  intro b _
  simp [same b.token]

end HarnessSecurity.NestedCleanup.Shared
