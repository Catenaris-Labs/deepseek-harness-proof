import PiMcpDiscovery
import ImageRequest
import «PiMcpClientAuthProgram.types»

namespace HarnessSecurity.PiMcpClientAuth
open PiMcpDiscovery
open PiBody (Value)

structure Client where
  id : String
  secret : Option String
  hint : Option String
  deriving Repr, DecidableEq

def material (c : Client) := c.secret.filter (· != "")

def chooseMethod (c : Client) (methods : List String) : String :=
  let hint := c.hint.getD ""
  Pure.caMethod hint (Pure.caKnown hint) (material c).isSome methods.isEmpty
    (methods.contains hint) (methods.contains "client_secret_basic")
    (methods.contains "client_secret_post") (methods.contains "none")

def basic (id secret : String) :=
  Pure.caHeader (ImageRequest.base64 (id ++ ":" ++ secret).toUTF8.data.toList)

def layout (c : Client) (m : String) : Option ClientAuth :=
  if m = "client_secret_basic" then (material c).map fun secret => .basic (basic c.id secret)
  else some (.form c.id (if m = "client_secret_post" then material c else none))

def methods (i : Info) := (i.metadata.map (·.supported)).getD []

def text : Value → Option String | .str v => some v | _ => none

/-- Typed client records. document is an already accepted client ID metadata
    document. A configured client is the effective provider constructor value. -/
def selectClient (url : String) (k : PiMcpOAuthStore.Keys) (configured : Option Value)
    (disk : PiMcpOAuthStore.Disk) (document : Option String) : Option Client :=
  let v := PiMcpRecovery.client configured url k disk
  match v with
  | .undef | .null => document.map fun id => ⟨id,none,none⟩
  | _ => (text (v.get "client_id")).map fun id =>
      ⟨id,text (v.get "client_secret"),text (v.get "token_endpoint_auth_method")⟩

def selectedWire (req : Request) (c : Client) (advertised : List String) (rs : List PiRedirect.Reply) :=
  (layout c (chooseMethod c advertised)).toList.flatMap fun auth => dispatches req auth rs

def refreshWire (parse : Parse) (server : Url) (i : Info) (name : String)
    (configured : Option Value) (document : Option String) (clientDisk tokenDisk : PiMcpOAuthStore.Disk)
    (rs : List PiRedirect.Reply) : List PiRedirect.Hop := (do
  let k := PiMcpOAuthStore.keys name server.href
  let c ← selectClient server.href k configured clientDisk document
  let token ← (PiMcpRecovery.retryGrant server.href k configured document.isSome clientDisk tokenDisk).bind text
  let req ← post parse server (some i) (some token)
  return selectedWire req c (methods i) rs).getD []

def configuredClient (id secret : Option String) : Option Value := do
  let clientId ← id.filter (· != "")
  return .obj ([("client_id",.str clientId)] ++
    ((secret.filter (· != "")).toList.map fun key => ("client_secret",.str key)))

def stockRefresh (parse server i name id secret doc clients tokens rs) :=
  refreshWire parse server i name (configuredClient id secret) doc clients tokens rs

theorem configured_overrides_file (url k record disk₁ disk₂ doc) :
    selectClient url k (some record) disk₁ doc = selectClient url k (some record) disk₂ doc := rfl

theorem method_rotation (a b : Client) (advertised : List String)
    (hint : a.hint = b.hint) (availability : (material a).isSome = (material b).isSome) :
    chooseMethod a advertised = chooseMethod b advertised := by simp [chooseMethod,hint,availability]

theorem accepted_hint (c : Client) (advertised : List String) (hint : String)
    (provided : c.hint = some hint) (known : Pure.caKnown hint = true)
    (compatible : advertised.isEmpty = true ∨ advertised.contains hint = true) :
    chooseMethod c advertised = hint := by
  rcases compatible with h | h
  · simp [chooseMethod,provided,known,Pure.caMethod,h]
  · have mem : hint ∈ advertised := by simpa using h
    simp [chooseMethod,provided,known,Pure.caMethod,mem]

theorem basic_requires_secret (c : Client) (advertised : List String) (req : Request) (rs : List PiRedirect.Reply)
    (choice : chooseMethod c advertised = "client_secret_basic") (absent : material c = none) :
    selectedWire req c advertised rs = [] := by simp [selectedWire,choice,layout,absent]

theorem basic_prefix (req : Request) (c : Client) (advertised : List String) (s : String)
    (rs : List PiRedirect.Reply) (choice : chooseMethod c advertised = "client_secret_basic")
    (found : material c = some s) :
    let trace := selectedWire req c advertised rs
    PiMcpRedirect.disclosed trace =
      (trace.takeWhile (fun h => h.target.origin == req.url.target.origin)).map (fun h => (h.target,basic c.id s)) := by
  simp only [selectedWire,choice,layout,ite_true,found,Option.map_some,Option.toList_some,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]
  exact PiMcpRedirect.exact_prefix _ _ _ _ _ rfl rfl

theorem post_form_recipients (req : Request) (c : Client) (advertised : List String)
    (rs : List PiRedirect.Reply) (choice : chooseMethod c advertised = "client_secret_post") :
    PiOAuthTransport.formSends (selectedWire req c advertised rs) =
      (PiOAuthTransport.destinations req.url.target Pure.piRedirectLimit.toNat rs).map
        (fun dst => (dst,formBytes req (.form c.id (material c)))) := by
  simp [selectedWire,choice,layout,dispatches]
  exact PiOAuthTransport.post_form_destinations _ _ _ _ rfl rfl

theorem basic_outside_independent (req : Request) (id a b : String) (rs : List PiRedirect.Reply) :
    PiMcpRedirect.outside req.url.target.origin (dispatches req (.basic (basic id a)) rs) =
    PiMcpRedirect.outside req.url.target.origin (dispatches req (.basic (basic id b)) rs) := by
  exact PiMcpRedirect.outside_observations_independent
    (.post (formBytes req (.basic (basic id a)))) req.url.target _ _ _ rs

/-- Keep complete modeled hops outside the allowed set. The proof applies to
    differing form bytes and preserves target, chooseMethod, headers and body there. -/
def outside (allow : PiRedirect.Target → Bool) (hs : List PiRedirect.Hop) :=
  hs.filter (fun h => !(allow h.target))

private theorem outside_hide (allow : PiRedirect.Target → Bool) (hs : List PiRedirect.Hop)
    (gone : ∀ h ∈ hs, allow h.target = false → h.body = none) :
    outside allow hs = outside allow (hs.map PiOAuthTransport.hideForm) := by
  induction hs with
  | nil => rfl
  | cons h rest ih =>
    have tail := ih (fun q mem => gone q (List.mem_cons_of_mem _ mem))
    cases approved : allow h.target
    · have miss := gone h (by simp) approved
      have unaltered : PiOAuthTransport.hideForm h = h := by cases h; simp_all [PiOAuthTransport.hideForm]
      simpa [outside,unaltered,approved] using tail
    · simpa [outside,PiOAuthTransport.hideForm,approved] using tail

private theorem form_outside (req : Request) (auth : ClientAuth) (rs : List PiRedirect.Reply)
    (allow : PiRedirect.Target → Bool)
    (covers : ∀ d ∈ PiOAuthTransport.destinations req.url.target Pure.piRedirectLimit.toNat rs, allow d = true) :
    outside allow (dispatches req auth rs) =
      outside allow (PiRedirect.hops (PiOAuthTransport.hideForm (firstHop req auth)) Pure.piRedirectLimit.toNat rs) := by
  rw [outside_hide allow (dispatches req auth rs),dispatches,PiOAuthTransport.hide_trace]
  intro h mem unseen
  cases present : h.body with
  | none => rfl
  | some b =>
    have obs : (h.target,b) ∈ PiOAuthTransport.formSends (dispatches req auth rs) :=
      List.mem_filterMap.mpr ⟨h,mem,by simp [present]⟩
    have yes := (authorized_form_iff req auth rs (fun t => allow t = true)).mpr covers _ _ obs
    simp [unseen] at yes

theorem form_outside_independent (req : Request) (id : String) (a b : Option String)
    (rs : List PiRedirect.Reply) (allow : PiRedirect.Target → Bool)
    (covers : ∀ d ∈ PiOAuthTransport.destinations req.url.target Pure.piRedirectLimit.toNat rs, allow d = true) :
    outside allow (dispatches req (.form id a) rs) = outside allow (dispatches req (.form id b) rs) := by
  rw [form_outside _ _ _ _ covers,form_outside _ (.form id b) _ _ covers]
  rfl

theorem public_method_independent (req : Request) (a b : Client) (advertised : List String)
    (rs : List PiRedirect.Reply) (id : a.id = b.id)
    (left : chooseMethod a advertised = "none") (right : chooseMethod b advertised = "none") :
    selectedWire req a advertised rs = selectedWire req b advertised rs := by
  simp [selectedWire,left,right,layout,id]

private def sameOriginTargets (root : PiRedirect.Origin) (hs : List PiRedirect.Hop) :=
  (hs.takeWhile (fun h => h.target.origin == root)).map (·.target)

/-- Address list independent of the secret. A return to the initial origin
    after leaving it does not put that address back in the header recipients. -/
def basicTargets (req : Request) (rs : List PiRedirect.Reply) :=
  sameOriginTargets req.url.target.origin (dispatches req (.basic "") rs)

private theorem targets_erase (root : PiRedirect.Origin) (hs : List PiRedirect.Hop) :
    sameOriginTargets root (hs.map PiRedirect.eraseAuth) = sameOriginTargets root hs := by
  induction hs with
  | nil => rfl
  | cons h rest ih =>
    have target : (PiRedirect.eraseAuth h).target = h.target := rfl
    cases same : h.target.origin == root
    · simp only [sameOriginTargets,List.map_cons,List.takeWhile,target,same]
    · simpa only [sameOriginTargets,List.map_cons,List.takeWhile,target,same] using congrArg (List.cons h.target) ih

theorem basic_targets_exact (req : Request) (header : String) (rs : List PiRedirect.Reply) :
    (PiMcpRedirect.disclosed (dispatches req (.basic header) rs)).map Prod.fst = basicTargets req rs := by
  have traced := PiMcpRedirect.exact_prefix req.url.target.origin header
    (firstHop req (.basic header)) Pure.piRedirectLimit.toNat rs rfl rfl
  unfold dispatches
  rw [traced,List.map_map]
  change sameOriginTargets _ _ = sameOriginTargets _ _
  rw [← targets_erase req.url.target.origin (PiRedirect.hops _ _ _),
      ← targets_erase req.url.target.origin (dispatches req (.basic "") rs)]
  unfold dispatches
  rw [PiRedirect.redirected_public_trace,PiRedirect.redirected_public_trace]
  rfl

private theorem outside_erase (allow : PiRedirect.Target → Bool) (hs : List PiRedirect.Hop)
    (safe : ∀ h ∈ hs, allow h.target = false → h.auth = none) :
    outside allow hs = outside allow (hs.map PiRedirect.eraseAuth) := by
  induction hs with
  | nil => rfl
  | cons h rest ih =>
    have tail := ih (fun q mem => safe q (List.mem_cons_of_mem _ mem))
    cases approved : allow h.target
    · have miss := safe h (by simp) approved
      have unaltered : PiRedirect.eraseAuth h = h := by cases h; simp_all [PiRedirect.eraseAuth]
      simpa [outside,unaltered,approved] using tail
    · simpa [outside,PiRedirect.eraseAuth,approved] using tail

private theorem basic_outside (req : Request) (header : String) (rs : List PiRedirect.Reply)
    (allow : PiRedirect.Target → Bool) (covers : ∀ d ∈ basicTargets req rs, allow d = true) :
    outside allow (dispatches req (.basic header) rs) =
      outside allow (PiRedirect.hops (PiRedirect.eraseAuth (firstHop req (.basic header))) Pure.piRedirectLimit.toNat rs) := by
  rw [outside_erase allow (dispatches req (.basic header) rs),dispatches,PiRedirect.redirected_public_trace]
  intro h mem unseen
  cases held : h.auth with
  | none => rfl
  | some v =>
    have pair : (h.target,v) ∈ PiMcpRedirect.disclosed (dispatches req (.basic header) rs) :=
      List.mem_filterMap.mpr ⟨h,mem,by simp [held]⟩
    have seen := List.mem_map_of_mem (f := Prod.fst) pair
    rw [basic_targets_exact] at seen
    have yes := covers h.target seen
    simp [unseen] at yes

/-- Replace only the client's secret, keeping its availability, public inputs
    and admitted server replies fixed. Compare complete unauthorized hops. -/
theorem secret_substitution (req : Request) (a b : Client) (advertised : List String)
    (rs : List PiRedirect.Reply) (allow : PiRedirect.Target → Bool)
    (id : a.id = b.id) (hint : a.hint = b.hint) (present : (material a).isSome = (material b).isSome)
    (headers : chooseMethod a advertised = "client_secret_basic" →
      ∀ d ∈ basicTargets req rs, allow d = true)
    (forms : chooseMethod a advertised = "client_secret_post" →
      ∀ d ∈ PiOAuthTransport.destinations req.url.target Pure.piRedirectLimit.toNat rs, allow d = true) :
    outside allow (selectedWire req a advertised rs) = outside allow (selectedWire req b advertised rs) := by
  have same := method_rotation a b advertised hint present
  by_cases header : chooseMethod a advertised = "client_secret_basic"
  · have other := same.symm.trans header
    cases x : material a <;> cases y : material b <;> simp [x,y] at present
    · simp [selectedWire,header,other,layout,x,y]
    · rename_i left right
      simp only [selectedWire,header,other,layout,ite_true,x,y,Option.map_some,Option.toList_some,
        List.flatMap_cons,List.flatMap_nil,List.append_nil,id]
      rw [basic_outside req _ rs allow (headers header),
          basic_outside req (basic b.id right) rs allow (headers header)]
      rfl
  · by_cases posted : chooseMethod a advertised = "client_secret_post"
    · have other := same.symm.trans posted
      simpa [selectedWire,posted,other,layout,id] using
        form_outside_independent req b.id (material a) (material b) rs allow (forms posted)
    · simp [selectedWire,← same,layout,header,posted,id]

/-- Trace one dispatch to both provider reads: the client chosen when client
    information was read and the refresh token chosen when tokens were read. -/
theorem refresh_dispatch_source (parse server i name conf doc clients tokens rs h)
    (member : h ∈ refreshWire parse server i name conf doc clients tokens rs) :
    let k := PiMcpOAuthStore.keys name server.href
    ∃ (c : Client) (req : Request) (auth : ClientAuth), selectClient server.href k conf clients doc = some c ∧
      ((PiMcpRecovery.row server.href k tokens).get "tokens").get "refresh_token" = .str req.grant ∧
      audience parse server i.resource = some req.resource ∧ endpoint parse i = some req.url ∧
      layout c (chooseMethod c (methods i)) = some auth ∧ h ∈ dispatches req auth rs := by
  dsimp only
  let k := PiMcpOAuthStore.keys name server.href
  cases hc : selectClient server.href k conf clients doc with
  | none => simp [refreshWire,k,hc] at member
  | some c =>
    cases ht : PiMcpRecovery.retryGrant server.href k conf doc.isSome clients tokens with
    | none => simp [refreshWire,k,hc,ht] at member
    | some v =>
      have origin := (PiMcpRecovery.retry_grant_origin _ _ _ _ _ _ _ ht).1.symm
      cases v <;> try simp [refreshWire,k,hc,ht,text] at member
      rename_i key
      cases hr : post parse server (some i) (some key) with
      | none => simp [hr] at member
      | some req =>
        obtain ⟨found,eqn,au,ep,g⟩ := post_origin _ _ _ _ _ hr
        cases eqn
        cases g
        cases ha : layout c (chooseMethod c (methods i)) with
        | none => simp [hr,selectedWire,ha] at member
        | some auth =>
          exact ⟨c,req,auth,rfl,origin,au,ep,ha,by simpa [hr,selectedWire,ha] using member⟩

/-- A Basic Authorization observation in a stock retry must derive from its
    selected client, advertised methods, and the selected endpoint's origin. -/
theorem retry_basic_source (parse server i name conf doc clients tokens rs h value)
    (member : h ∈ refreshWire parse server i name conf doc clients tokens rs)
    (observed : h.auth = some value) :
    ∃ (c : Client) (req : Request) (s : String), selectClient server.href (PiMcpOAuthStore.keys name server.href) conf clients doc = some c ∧
      chooseMethod c (methods i) = "client_secret_basic" ∧ material c = some s ∧
      endpoint parse i = some req.url ∧ h.target.origin = req.url.target.origin ∧ value = basic c.id s := by
  obtain ⟨c,req,auth,client,_,_,ep,mode,mem⟩ := refresh_dispatch_source _ _ _ _ _ _ _ _ _ _ member
  by_cases choice : chooseMethod c (methods i) = "client_secret_basic"
  · cases hs : material c with
    | none => simp [layout,choice,hs] at mode
    | some s =>
      simp [layout,choice,hs] at mode
      subst auth
      have first : PiRedirect.within req.url.target.origin (basic c.id s) (firstHop req (.basic (basic c.id s))) := by
        simp [PiRedirect.within,firstHop]
      obtain ⟨origin,source⟩ := PiRedirect.all_hops_bound _ _ _ _ _ first h mem value observed
      exact ⟨c,req,s,client,choice,hs,ep,origin,source⟩
  · simp [layout,choice] at mode
    subst auth
    have absent := PiRedirect.absent_header_stays_absent _ rs Pure.piRedirectLimit.toNat rfl h mem
    simp [observed] at absent


open PiMcpOAuthStore

def afterClientLookup (k : Keys) (configured : Option Value) (disk : Disk) :=
  if configured.isSome then disk else next ⟨k,.load⟩ disk

/-- From the client lookup in refreshOnly. Only a file-backed client runs the
    potentially migrating load. Transactions are serialized store operations
    before this lookup and between it and the separate grant read. -/
def scheduledRefresh (parse : Parse) (server : Url) (i : Info) (name : String)
    (id secret doc : Option String) (initial : Disk) (before between : List Tx)
    (replies : List PiRedirect.Reply) :=
  let k := keys name server.href
  let first := run initial before
  let afterClient := afterClientLookup k (configuredClient id secret) first
  stockRefresh parse server i name id secret doc first (run afterClient between) replies

private theorem same_wire_of_rows (parse server i name conf doc clients clients' tokens tokens' replies)
    (hc : PiMcpRecovery.row server.href (keys name server.href) clients =
      PiMcpRecovery.row server.href (keys name server.href) clients')
    (ht : PiMcpRecovery.row server.href (keys name server.href) tokens =
      PiMcpRecovery.row server.href (keys name server.href) tokens') :
    refreshWire parse server i name conf doc clients tokens replies =
      refreshWire parse server i name conf doc clients' tokens' replies := by
  let k := keys name server.href
  have client : PiMcpRecovery.client conf server.href k clients = PiMcpRecovery.client conf server.href k clients' := by
    unfold PiMcpRecovery.client
    rw [hc]
  have selection : selectClient server.href k conf clients doc = selectClient server.href k conf clients' doc := by
    unfold selectClient
    rw [client]
  have grant : PiMcpRecovery.retryGrant server.href k conf doc.isSome clients tokens =
      PiMcpRecovery.retryGrant server.href k conf doc.isSome clients' tokens' := by
    unfold PiMcpRecovery.retryGrant
    rw [client,ht]
  dsimp only [k] at selection grant
  simp only [refreshWire,selection,grant]

private theorem named_plan (k : Keys) (d : Disk) (exists_ : (d k.current).truth = true) :
    plan ⟨k,.load⟩ d = (d k.current,.keep) := by
  simp [plan,Pure.msKeep,exists_]

private theorem named_schedule (parse server i name id secret doc d before between replies)
    (presentRow : (d (keys name server.href).current).truth = true)
    (foreign : ∀ t ∈ before ++ between, ¬ owns t.target (keys name server.href).current) :
    scheduledRefresh parse server i name id secret doc d before between replies =
      stockRefresh parse server i name id secret doc d d replies := by
  let k := keys name server.href
  have first : run d before k.current = d k.current :=
    history_frame _ _ _ (fun t h => foreign t (List.mem_append_left _ h))
  have loaded := named_plan k (run d before) (first ▸ presentRow)
  have unchanged : next ⟨k,.load⟩ (run d before) = run d before := by
    simp [next,loaded,Edit.apply]
  have last_ : run (run d before) between k.current = d k.current :=
    (history_frame _ _ _ (fun t h => foreign t (List.mem_append_right _ h))).trans first
  dsimp only [k] at unchanged
  simp only [scheduledRefresh,afterClientLookup,unchanged,ite_self]
  apply same_wire_of_rows <;> unfold PiMcpRecovery.row
  · rw [loaded,named_plan k d presentRow,first]
  · rw [named_plan k _ (last_ ▸ presentRow),named_plan k d presentRow,last_]

/-- Noninterference of named credential files through the refresh request and
    all modeled redirects. The two histories can differ in both operations
    and secrets, even at the shared legacy URL key. -/
theorem named_refresh_isolated (parse server i name id secret doc a b beforeA betweenA beforeB betweenB replies)
    (named : (a (keys name server.href).current).truth = true)
    (same : a (keys name server.href).current = b (keys name server.href).current)
    (left : ∀ t ∈ beforeA ++ betweenA, ¬ owns t.target (keys name server.href).current)
    (right : ∀ t ∈ beforeB ++ betweenB, ¬ owns t.target (keys name server.href).current) :
    scheduledRefresh parse server i name id secret doc a beforeA betweenA replies =
      scheduledRefresh parse server i name id secret doc b beforeB betweenB replies := by
  have populated := same ▸ named
  rw [named_schedule _ _ _ _ _ _ _ _ _ _ _ named left,
      named_schedule _ _ _ _ _ _ _ _ _ _ _ populated right]
  apply same_wire_of_rows <;> simp [PiMcpRecovery.row,named_plan _ _ named,named_plan _ _ populated,same]


/-- Disjoint accounts are isolated even before the first named record exists.
    A file-backed client may migrate the legacy row before the grant is read. -/
theorem disjoint_refresh_isolated (parse server i name id secret doc a b beforeA betweenA beforeB betweenB replies)
    (initial : agree (keys name server.href) a b)
    (left : ∀ t ∈ beforeA ++ betweenA, ∀ q, owns (keys name server.href) q → ¬ owns t.target q)
    (right : ∀ t ∈ beforeB ++ betweenB, ∀ q, owns (keys name server.href) q → ¬ owns t.target q) :
    scheduledRefresh parse server i name id secret doc a beforeA betweenA replies =
      scheduledRefresh parse server i name id secret doc b beforeB betweenB replies := by
  let k := keys name server.href
  have first := histories_agree k a b beforeA beforeB initial
    (fun t h => left t (List.mem_append_left _ h)) (fun t h => right t (List.mem_append_left _ h))
  have afterRead : agree k (afterClientLookup k (configuredClient id secret) (run a beforeA))
      (afterClientLookup k (configuredClient id secret) (run b beforeB)) := by
    unfold afterClientLookup
    split
    · exact first
    · exact next_agrees ⟨k,.load⟩ _ _ first
  have last_ := histories_agree k _ _ betweenA betweenB afterRead
    (fun t h => left t (List.mem_append_right _ h)) (fun t h => right t (List.mem_append_right _ h))
  apply same_wire_of_rows
  · exact congrArg (fun p : Value × Edit => PiMcpRefresh.base server.href p.1) (plan_local ⟨k,.load⟩ _ _ first)
  · exact congrArg (fun p : Value × Edit => PiMcpRefresh.base server.href p.1) (plan_local ⟨k,.load⟩ _ _ last_)

end HarnessSecurity.PiMcpClientAuth
