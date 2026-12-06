import PiPendingTools

namespace HarnessSecurity.PiToolSearchAuthority
open PiInvocation PiRestoreTools PiPendingTools

def candidates (x : Live) :=
  x.catalog.keys.filter fun k => Pure.pptSearchable (x.catalog.cfg.exposure k) && !(names x.state).contains k

/-- Security projection of stock BM25. Empty-query/document guards and
    score-zero skips can exclude names. Sorting by any ranking of the retained
    documents and taking the prefix cannot introduce a name. -/
def rankedNames (x : Live) (keep : String → Bool) (before : String → String → Bool) (limit : Nat) :=
  (((candidates x).filter keep).mergeSort before).take limit

def loadMatches (x : Live) (hits : List String) :=
  if hits.isEmpty then x else step x (.set (names x.state ++ hits))

theorem receipt_source (x : Live) (keep : String → Bool) (before : String → String → Bool)
    (limit : Nat) (key : String) (hit : key ∈ rankedNames x keep before limit) :
    key ∈ x.catalog.keys ∧ key ∉ names x.state ∧
      (x.catalog.cfg.exposure key = "codemode" ∨ x.catalog.cfg.exposure key = "deferred") := by
  have kept := (List.mergeSort_perm ..).mem_iff.mp (List.mem_of_mem_take hit)
  have found := (List.mem_filter.mp ((List.mem_filter.mp kept).1))
  exact ⟨found.1,by simpa [Pure.pptSearchable,and_comm] using found.2⟩

private theorem name_of_binding (c : Catalog) (key : String) (t : Tool)
    (bound : registry c.cfg c.all key = some t) : t.name = key :=
  ((registered_iff _ _ _ _).mp bound).2.1

/-- Even a name in the returned loaded list has to pass the live activation
    policy to become an active binding. -/
theorem receipt_activates_iff (x : Live) (hits : List String) (t : Tool) (inResult : t.name ∈ hits) :
    t ∈ (loadMatches x hits).state.active ↔
      canActivate x.catalog.cfg (registry x.catalog.cfg x.catalog.all) t.name = true ∧
      registry x.catalog.cfg x.catalog.all t.name = some t := by
  have ne : hits.isEmpty = false := by cases hits <;> simp_all
  let req := names x.state ++ hits
  have live : (loadMatches x hits).state.active = selected x.catalog x.state req := by
    simp only [loadMatches,ne,Bool.false_eq_true,ite_false,step,req]
    split <;> rfl
  rw [live]
  constructor
  · intro active
    obtain ⟨k,_,ok,bound⟩ := (model_tool_iff ..).mp active
    simpa only [name_of_binding _ k _ bound] using And.intro ok bound
  · rintro ⟨ok,bound⟩
    exact (model_tool_iff ..).mpr ⟨t.name,List.mem_append_right _ inResult,ok,bound⟩

/-- With the stock search definition in a stable registry, every name reported
    as loaded is active after the call and bound to its current implementation. -/
theorem loaded_name_is_active (x : Live) (keep : String → Bool) (before : String → String → Bool)
    (limit : Nat) (key : String) (search : (registry x.catalog.cfg x.catalog.all "tool_search").isSome = true)
    (hit : key ∈ rankedNames x keep before limit) :
    ∃ t, registry x.catalog.cfg x.catalog.all key = some t ∧ t.name = key ∧
      t ∈ (loadMatches x (rankedNames x keep before limit)).state.active := by
  obtain ⟨member,_,level⟩ := receipt_source x keep before limit key hit
  obtain ⟨t,registered,eq⟩ := List.mem_map.mp member
  have bound := (values_iff ..).mp registered
  have enabled : canActivate x.catalog.cfg (registry x.catalog.cfg x.catalog.all) key = true := by
    rcases level with lev | lev <;> simp [canActivate,Pure.piCanActivate,lev,search]
  refine ⟨t,by simpa [eq] using bound,eq,?_⟩
  exact (receipt_activates_iff x _ t (by simpa [eq] using hit)).2 ⟨by simpa [eq] using enabled,bound⟩

/-- An additive stock search cannot revoke the pending right to a later
    registration if the active tools still satisfy the same registry policy. -/
theorem pending_unregistered_survives_search (x : Live) (key : String) (hits : List String)
    (pending : key ∈ x.state.pending) (missing : registry x.catalog.cfg x.catalog.all key = none)
    (stable : ∀ t ∈ x.state.active, registry x.catalog.cfg x.catalog.all t.name = some t ∧
      canActivate x.catalog.cfg (registry x.catalog.cfg x.catalog.all) t.name = true) :
    key ∈ (loadMatches x hits).state.pending := by
  by_cases empty : hits.isEmpty
  · simpa [loadMatches,empty] using pending
  · have ne : hits.isEmpty = false := by simpa using empty
    let req := names x.state ++ hits
    let tools := selected x.catalog x.state req
    have retained (k : String) (old : k ∈ names x.state) : k ∈ tools.map Tool.name := by
      obtain ⟨t,member,eq⟩ := List.mem_map.mp old
      have auth := stable t member
      exact List.mem_map.mpr ⟨t,(model_tool_iff ..).mpr
        ⟨t.name,List.mem_append_left _ (by simpa [eq] using old),auth.2,auth.1⟩,eq⟩
    have noLoss : lost x.state tools = false := by
      apply List.any_eq_false.mpr
      intro k old
      simp [Pure.pptLost,retained k old]
    have absent : key ∉ tools.map Tool.name := by
      rintro member
      obtain ⟨t,selectedTool,eq⟩ := List.mem_map.mp member
      obtain ⟨k,_,_,bound⟩ := (model_tool_iff ..).mp selectedTool
      have same : k = key := (name_of_binding _ _ _ bound).symm.trans eq
      simp [same,missing] at bound
    have kept : survives x key (.set req) = true := by
      change (!lost x.state tools && !(tools.map Tool.name).contains key) = true
      simp [noLoss,absent]
    simp only [loadMatches,ne,Bool.false_eq_true,ite_false]
    exact (pending_step _ _ _).mpr ⟨pending,kept⟩

/-- No query can newly expose a direct or hidden tool through stock search.
    This statement concerns the next model-call loadout, not nested callers. -/
theorem new_model_entry (x : Live) (keep : String → Bool) (before : String → String → Bool)
    (limit : Nat) (route : PermissionEntry.PiRoute) (c : Call) (g : Gates) (code : Codec)
    (ctx : Bool) (e : PiInvocation.Entry) (newName : c.name ∉ names x.state)
    (body : enter route (loadMatches x (rankedNames x keep before limit)).state.active c g code ctx = some e) :
    c.name ∈ rankedNames x keep before limit ∧
    (x.catalog.cfg.exposure c.name = "codemode" ∨ x.catalog.cfg.exposure c.name = "deferred") ∧
    registry x.catalog.cfg x.catalog.all c.name = some e.tool ∧
    canActivate x.catalog.cfg (registry x.catalog.cfg x.catalog.all) c.name = true := by
  let hits := rankedNames x keep before limit
  by_cases empty : hits.isEmpty
  · have prior : (loadMatches x hits).state.active = x.state.active := by simp [loadMatches,empty]
    change enter route (loadMatches x hits).state.active c g code ctx = some e at body
    rw [prior] at body
    have found := ((enter_iff ..).mp body).1
    have named : e.tool.name = c.name := by simpa [selection] using List.find?_some found
    exact False.elim (newName (List.mem_map.mpr ⟨e.tool,List.mem_of_find?_eq_some found,named⟩))
  · have ne : hits.isEmpty = false := by simpa using empty
    have active : (loadMatches x hits).state.active = selected x.catalog x.state (names x.state ++ hits) := by
      simp only [loadMatches,ne,Bool.false_eq_true,ite_false,step]
      split <;> rfl
    change enter route (loadMatches x hits).state.active c g code ctx = some e at body
    rw [active] at body
    obtain ⟨source,enabled,reg⟩ := model_enter_authority _ _ _ _ _ _ _ _ _ _ body
    have matched := (List.mem_append.mp source).resolve_left newName
    exact ⟨matched,(receipt_source x keep before limit _ matched).2.2,reg,enabled⟩

end HarnessSecurity.PiToolSearchAuthority
