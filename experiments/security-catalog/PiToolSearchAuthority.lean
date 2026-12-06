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

private theorem active_of_nonempty (x : Live) (hits : List String) (h : hits.isEmpty = false) :
    (loadMatches x hits).state.active = selected x.catalog x.state (names x.state ++ hits) := by
  simp only [loadMatches,h,Bool.false_eq_true,ite_false,step]
  split <;> rfl

private theorem direct_was_active (x : Live) (keep : String → Bool) (before : String → String → Bool)
    (limit : Nat) (k : String) (level : x.catalog.cfg.exposure k = "direct")
    (member : k ∈ names (loadMatches x (rankedNames x keep before limit)).state) : k ∈ names x.state := by
  let hits := rankedNames x keep before limit
  change k ∈ names (loadMatches x hits).state at member
  cases empty : hits.isEmpty with
  | true => simpa [loadMatches,empty] using member
  | false =>
    unfold names at member
    rw [active_of_nonempty x hits empty] at member
    obtain ⟨t,active,eq⟩ := List.mem_map.mp member
    obtain ⟨key,req,_,bound⟩ := (model_tool_iff ..).mp active
    have same := (name_of_binding _ _ _ bound).symm.trans eq
    subst key
    rcases List.mem_append.mp req with old | hit
    · exact old
    · have eligible := (receipt_source x keep before limit k hit).2.2
      simp [level] at eligible

/-- No extra assumptions about the old active list are needed to exclude a
    new nested body entry. The registry, gates and codec are held fixed. -/
theorem search_cannot_grant_nested_entry (x : Live) (keep : String → Bool)
    (before : String → String → Bool) (limit : Nat) (c : Call) (g : Gates) (code : Codec)
    (ctx : Bool) (e : PiInvocation.Entry)
    (body : enter .direct (nested x.catalog.cfg (names (loadMatches x (rankedNames x keep before limit)).state)
      (values x.catalog.cfg x.catalog.all)) c g code ctx = some e) :
    enter .direct (nested x.catalog.cfg (names x.state) (values x.catalog.cfg x.catalog.all))
      c g code ctx = some e := by
  obtain ⟨allowed,bound⟩ := nested_enter_authority _ _ _ _ _ _ _ _ body
  have prior : Pure.piCallable (x.catalog.cfg.exposure c.name) ((names x.state).contains c.name) = true := by
    by_cases d : x.catalog.cfg.exposure c.name = "direct"
    · simp [Pure.piCallable,d] at allowed ⊢
      exact direct_was_active x keep before limit c.name d allowed
    · simpa [Pure.piCallable,d] using allowed
  apply (enter_iff ..).mpr
  refine ⟨?_,((enter_iff ..).mp body).2⟩
  unfold selection
  rw [nested_lookup,values_find,prior]
  exact bound

/-- Stock search changes the model's loadout. For nested calls only direct
    names depend on that loadout. Every previously active direct binding must
    still be registrable and activatable for the preservation direction. -/
theorem search_preserves_nested_tools (x : Live) (keep : String → Bool)
    (before : String → String → Bool) (limit : Nat)
    (stable : ∀ t ∈ x.state.active, x.catalog.cfg.exposure t.name = "direct" →
      registry x.catalog.cfg x.catalog.all t.name = some t ∧
      canActivate x.catalog.cfg (registry x.catalog.cfg x.catalog.all) t.name = true) :
    nested x.catalog.cfg (names (loadMatches x (rankedNames x keep before limit)).state)
      (values x.catalog.cfg x.catalog.all) =
    nested x.catalog.cfg (names x.state) (values x.catalog.cfg x.catalog.all) := by
  let hits := rankedNames x keep before limit
  change nested _ (names (loadMatches x hits).state) _ = _
  by_cases empty : hits.isEmpty = true
  · simp [loadMatches,empty]
  have live : (loadMatches x hits).state.active = selected x.catalog x.state (names x.state ++ hits) := by
    apply active_of_nonempty
    simpa using empty
  have direct (k : String) (level : x.catalog.cfg.exposure k = "direct") :
      k ∈ names (loadMatches x hits).state ↔ k ∈ names x.state := by
    constructor
    · exact direct_was_active x keep before limit k level
    · intro h
      unfold names
      rw [live]
      obtain ⟨t,member,eq⟩ := List.mem_map.mp h
      obtain ⟨bound,enabled⟩ := stable t member (by simpa [eq] using level)
      exact List.mem_map.mpr ⟨t,(model_tool_iff ..).mpr
        ⟨t.name,List.mem_append_left _ (List.mem_map.mpr ⟨t,member,rfl⟩),enabled,bound⟩,eq⟩
  unfold nested
  congr 1
  funext t
  by_cases d : x.catalog.cfg.exposure t.name = "direct"
  · simp [Pure.piCallable,d,direct t.name d]
  · simp [Pure.piCallable,d]

/-- The same exact definition, schema, call ID and validated argument handle
    reach the nested body for identical hook, context and validation outcomes. -/
theorem search_preserves_nested_entry (x : Live) (keep : String → Bool)
    (before : String → String → Bool) (limit : Nat) (call : Call) (g : Gates) (code : Codec)
    (ctx : Bool)
    (stable : ∀ t ∈ x.state.active, x.catalog.cfg.exposure t.name = "direct" →
      registry x.catalog.cfg x.catalog.all t.name = some t ∧
      canActivate x.catalog.cfg (registry x.catalog.cfg x.catalog.all) t.name = true) :
    enter .direct (nested x.catalog.cfg (names (loadMatches x (rankedNames x keep before limit)).state)
      (values x.catalog.cfg x.catalog.all)) call g code ctx =
    enter .direct (nested x.catalog.cfg (names x.state) (values x.catalog.cfg x.catalog.all)) call g code ctx := by
  rw [search_preserves_nested_tools x keep before limit stable]

end HarnessSecurity.PiToolSearchAuthority
