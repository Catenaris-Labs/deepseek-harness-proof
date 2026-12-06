import SharedCleanup

namespace HarnessSecurity.NestedCleanup.Shared

open RestrictionHistory

/-- Apply the observed releases in their actual order to the permission store. -/
def undos (c : Catalog) (s : World) : List RestrictionOwner.Handle :=
  s.log.reverse.filterMap fun (_,id) => (c.token id).map fun t => ⟨c.owner id,t⟩

private theorem undo_origin (c : Catalog) (s : World) (token : Nat)
    (removed : token ∈ (undos c s).map RestrictionOwner.Handle.token) :
    ∃ i id, (i,id) ∈ s.log ∧ c.token id = some token := by
  obtain ⟨h,mem,atToken⟩ := List.mem_map.mp removed
  obtain ⟨⟨i,id⟩,inRev,atHandle⟩ := List.mem_filterMap.mp mem
  cases kind : c.token id with
  | none => simp [kind] at atHandle
  | some t =>
    simp [kind] at atHandle
    subst h
    exact ⟨i,id,List.mem_reverse.mp inRev,kind.trans (congrArg some atToken)⟩

theorem undo_tokens (c : Catalog) (s : World) (token : Nat) :
    token ∈ (undos c s).map RestrictionOwner.Handle.token ↔
      ∃ i id, (i,id) ∈ s.log ∧ c.token id = some token := by
  refine ⟨undo_origin c s token,?_⟩
  rintro ⟨i,id,mem,kind⟩
  apply List.mem_map.mpr
  refine ⟨⟨c.owner id,token⟩,List.mem_filterMap.mpr ⟨(i,id),List.mem_reverse.mpr mem,?_⟩,rfl⟩
  simp [kind]

/-- If neither form of a wrapper was handed to any group, its release
    requires running that wrapper as the root of the lane that released it. -/
theorem uncollected_release_root (c : Catalog) (es : List Registration) (root : Nat → Nat)
    (events : List Event) (i id : Nat) (noDirect : ∀ p, .collect p (.direct id) ∉ es)
    (noAlias : ∀ p, .collect p (.awaited id) ∉ es) (fired : (i,id) ∈ (execute c es root events).log) :
    root i = id := by
  have reach := ((schedule_safe c es root events).source i id fired).1
  cases reach with
  | start => rfl
  | @follow p _ _ _ edge =>
    obtain ⟨e,mem,eq⟩ := List.mem_map.mp edge
    cases e with
    | collect parent cb =>
      cases cb <;> simp_all [graphEvent,Callback.target]
    | _ => cases eq

/-- A newly visible inherited definition requires an actual release by an
    identified chain whose reachable restriction denied this exact key. -/
theorem restored_by_lane (c : Catalog) (es : List Registration) (root : Nat → Nat) (events : List Event)
    (state : RestrictionOwner.State) (key : String) (g : Option (ToolScope.Registration α))
    (a : List (Nat × Option (ToolScope.Registration α))) (o : Nat × Option (ToolScope.Registration α))
    (r : ToolScope.Registration α) (before : view (RestrictionOwner.live state) key g a o ≠ some r)
    (after : view (RestrictionOwner.live ((undos c (execute c es root events)).foldl RestrictionOwner.release state))
      key g a o = some r) :
    ∃ b ∈ RestrictionOwner.live state, b.scope ∈ (a ++ [o]).map Prod.fst ∧
      ToolScope.permits b.filter key = false ∧
      ∃ i id, (i,id) ∈ (execute c es root events).log ∧ c.token id = some b.token ∧
        Reach c (es.map graphEvent) (root i) (.wrapper id) := by
  rw [RestrictionOwner.release_batch,view_iff] at after
  have was := fun h => before ((view_iff ..).mpr h)
  rcases after with own | ⟨own,near,passes⟩
  · exact (was (Or.inl own)).elim
  · by_contra! missing
    apply was
    refine Or.inr ⟨own,near,?_⟩
    intro b live onPath
    by_cases fired : b.token ∈ (undos c (execute c es root events)).map RestrictionOwner.Handle.token
    · obtain ⟨i,id,logged,kind⟩ := undo_origin c _ _ fired
      cases denied : ToolScope.permits b.filter key with
      | true => rfl
      | false => exact (missing b live onPath denied i id logged kind ((schedule_safe ..).source i id logged).1).elim
    · exact passes b (List.mem_filter.mpr ⟨live,by simpa [List.contains_iff_mem] using fired⟩) onPath

/-- A step regains an executable candidate only under its original admission
    and exact current definition/registration identity. The released blocker
    traces both to an actual cleanup chain and to its accepted installation. -/
theorem step_restored_by_lane (c : Catalog) (es : List Registration) (root : Nat → Nat)
    (events : List Event) (state : RestrictionOwner.State) (d : Directory) (owner reader : Nat)
    (closed aborted : Bool) (rows admitted : List StepAdmission.Candidate) (tool : StepAdmission.Candidate)
    (acquired : StepAdmission.resolve aborted rows = some admitted)
    (before : tool ∉ StepAdmission.view closed owner reader (identityAt d (RestrictionOwner.live state)) admitted)
    (after : tool ∈ StepAdmission.view closed owner reader (identityAt d (RestrictionOwner.live
      ((undos c (execute c es root events)).foldl RestrictionOwner.release state))) admitted) :
    closed = false ∧ reader = owner ∧ tool ∈ rows ∧ StepAdmission.enabled tool = some true ∧
    identityAt d (RestrictionOwner.live ((undos c (execute c es root events)).foldl RestrictionOwner.release state))
      tool.name = some tool.identity ∧
    ∃ i id later req earlier scope, (i,id) ∈ (execute c es root events).log ∧
      Reach c (es.map graphEvent) (root i) (.wrapper id) ∧ c.token id = some earlier.length ∧
      (state.log.map Prod.snd).reverse = later ++ .request req true :: earlier ∧
      req.scope = some scope ∧ scope ∈ ((d.ancestors tool.name) ++ [d.own tool.name]).map Prod.fst ∧
      check req = "accepted" ∧ ToolScope.permits req.filter tool.name = false := by
  obtain ⟨opened,readerOk,inRows,enabled,now⟩ := (StepAdmission.usable_iff _ _ _ _ _ _ _ acquired _).mp after
  refine ⟨opened,readerOk,inRows,enabled,now,?_⟩
  let live := RestrictionOwner.live ((undos c (execute c es root events)).foldl RestrictionOwner.release state)
  cases slot : view live tool.name (d.global tool.name) (d.ancestors tool.name) (d.own tool.name) with
  | none => change (view live _ _ _ _).map _ = _ at now; simp [slot] at now
  | some entry =>
    have old : view (RestrictionOwner.live state) tool.name (d.global tool.name)
        (d.ancestors tool.name) (d.own tool.name) ≠ some entry := by
      intro same
      apply before
      apply (StepAdmission.usable_iff _ _ _ _ _ _ _ acquired _).mpr
      refine ⟨opened,readerOk,inRows,enabled,?_⟩
      change (view live _ _ _ _).map _ = _ at now
      simpa only [identityAt,same,slot] using now
    obtain ⟨b,member,path,denied,i,id,logged,token,reach⟩ :=
      restored_by_lane c es root events state _ _ _ _ entry old slot
    obtain ⟨later,e,earlier,seq,added,_⟩ := (binding_origin _ b).mp member
    obtain ⟨req,rfl,scope,position,mask,accepted⟩ := append_evidence _ _ _ added
    exact ⟨i,id,later,req,earlier,b.scope,logged,reach,token.trans (congrArg some position),
      seq,scope,path,accepted,mask ▸ denied⟩

end HarnessSecurity.NestedCleanup.Shared
