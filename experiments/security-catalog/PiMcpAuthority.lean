import «PiMcpProgram.types»
import PiTrust
import FilesTransport

namespace HarnessSecurity.PiMcpAuthority

structure Route where
  url : String
  provider : String
  deriving Repr, DecidableEq

/-- Projection of an ordinary validated server. A provider name represents an
    auth.provider in an HTTP entry; exposure, headers and MCP OAuth are separate. -/
structure Config where
  url : Option String
  provider : Option String
  enabled : Option Bool
  deriving Repr, DecidableEq

def Config.route (c : Config) : Option Route := do
  let url ← c.url
  let provider ← c.provider
  guard (!provider.isEmpty)
  return ⟨url,provider⟩

def Config.active (c : Config) := Pure.mcEnabled c.enabled.isSome (c.enabled.getD false)

structure Entry where
  config : Config
  fromProject : Bool
  deriving Repr, DecidableEq

/-- Map iteration order affects the wording of collision diagnostics. Only the
    existence of a conflicting namespace is observable at this boundary. -/
structure Table where
  names : List String
  lookup : String → Option Entry

def empty : Table := ⟨[],fun _ => none⟩

def put (t : Table) (n : String) (e : Entry) : Table :=
  ⟨if t.names.contains n then t.names else n :: t.names, fun k => if k = n then some e else t.lookup k⟩

def clashes (t : Table) (n : String) := t.names.any fun k =>
  k != n && k.replace "-" "_" == n.replace "-" "_"

structure Row where
  name : String
  /-- Presence in the parsed object, before validation. -/
  command : Bool
  url : Bool
  typ : Bool
  keys : List String
  /-- Success of validating a full entry or the merged override. Other
      validator fields and malformed files are projected at this boundary. -/
  otherChecks : Bool
  value : Config
  /-- The scheme and hostname produced by the URL parser for an HTTP entry
      whose well-formed provider auth reaches checkAuth. When the original
      validator takes another path its outcome is carried by otherChecks. -/
  httpAuth : Option (String × String)

def Row.valid (r : Row) :=
  r.otherChecks && r.httpAuth.elim true (fun u => Pure.mcProviderUrl u.1 u.2)

theorem validated_http_recipient (r : Row) (scheme host : String) (ok : r.valid = true)
    (checked : r.httpAuth = some (scheme,host)) :
    scheme = "https:" ∨ (scheme = "http:" ∧ (host = "localhost" ∨ host = "127.0.0.1" ∨ host = "[::1]")) := by
  simp [Row.valid,checked,Pure.mcProviderUrl] at ok
  grind

def overlay (base : Entry) (patch : Config) : Entry :=
  {base with config := {base.config with enabled := patch.enabled.orElse (fun _ => base.config.enabled)}}

def step (project : Bool) (t : Table) (r : Row) : Table :=
  if project && Pure.mcOverride r.command r.url r.typ then
    match t.lookup r.name with
    | some base => if r.valid && r.keys.all Pure.mcOverrideKey then put t r.name (overlay base r.value) else t
    | none => t
  else if !r.valid || clashes t r.name ||
      Pure.mcDeny (if project then "project" else "global") r.value.url.isSome r.value.provider.isSome then t
  else put t r.name ⟨r.value,project⟩

def load (trusted : Bool) (global localRows : List Row) : Table :=
  let base := global.foldl (step false) empty
  if trusted then localRows.foldl (step true) base else base

theorem untrusted_project_independent (global a b : List Row) :
    load false global a = load false global b := rfl

theorem project_file_requires_trust_probe (others : List String) (ancestors : List (Bool × Bool)) :
    PiTrust.protectedResources ("mcp.json" :: others) ancestors = true := by
  simp [PiTrust.protectedResources,Pure.piTrustFiles]

theorem override_fields (s : String) : Pure.mcOverrideKey s = true ↔
    s = "enabled" ∨ s = "exposure" ∨ s = "toolExposure" := by
  simp [Pure.mcOverrideKey]

theorem overlay_keeps_endpoint (old : Entry) (p : Config) :
    (overlay old p).config.route = old.config.route ∧ (overlay old p).fromProject = old.fromProject := ⟨rfl,rfl⟩

def binding (t : Table) (name : String) := (t.lookup name).bind (fun e => e.config.route)

private theorem put_binding (t : Table) (n k : String) (e : Entry) :
    binding (put t n e) k = if k = n then e.config.route else binding t k := by
  by_cases h : k = n <;> simp [put,binding,h]

private theorem project_step (t : Table) (r : Row) (k : String) (p : Route)
    (hit : binding (step true t r) k = some p) : binding t k = some p := by
  simp only [step,ite_true,Bool.true_and] at hit
  split at hit
  · split at hit
    next e found =>
      split at hit
      · rw [put_binding] at hit
        split at hit
        next h => subst k; simpa [binding,found,overlay_keeps_endpoint] using hit
        next => exact hit
      · exact hit
    next => exact hit
  · split at hit
    · exact hit
    next accepted =>
      rw [put_binding] at hit
      split at hit
      · cases h : r.value.url <;> cases v : r.value.provider <;>
          simp [Config.route,h,v,Pure.mcDeny] at hit accepted
      · exact hit

theorem project_cannot_rebind (rows : List Row) (t : Table) (k : String) (p : Route)
    (hit : binding (rows.foldl (step true) t) k = some p) : binding t k = some p := by
  induction rows generalizing t with
  | nil => exact hit
  | cons r rs ih => exact project_step _ _ _ _ (ih _ hit)

private theorem global_origin (rows : List Row) (t : Table) (k : String) (p : Route)
    (hit : binding (rows.foldl (step false) t) k = some p) :
    binding t k = some p ∨ ∃ r ∈ rows, r.name = k ∧ r.valid = true ∧ r.value.route = some p := by
  induction rows generalizing t with
  | nil => exact Or.inl hit
  | cons r rs ih =>
    rcases ih _ hit with now | ⟨v,mem,rest⟩
    · unfold step at now
      simp only [Bool.false_and,Bool.false_eq_true,ite_false] at now
      split at now
      · exact Or.inl now
      next allowed =>
        rw [put_binding] at now
        split at now
        next same =>
          have valid : r.valid = true := by cases v : r.valid <;> simp_all
          exact Or.inr ⟨r,by simp,same.symm,valid,now⟩
        next => exact Or.inl now
    · exact Or.inr ⟨v,List.mem_cons_of_mem _ mem,rest⟩

theorem file_provider_origin (trusted : Bool) (global project : List Row) (k : String) (p : Route)
    (hit : binding (load trusted global project) k = some p) :
    binding (global.foldl (step false) empty) k = some p ∧
      ∃ r ∈ global, r.name = k ∧ r.valid = true ∧ r.value.route = some p := by
  have base : binding (global.foldl (step false) empty) k = some p := by
    cases trusted
    · exact hit
    · exact project_cannot_rebind _ _ _ _ hit
  refine ⟨base,?_⟩
  rcases global_origin _ _ _ _ base with h | h
  · simp [empty,binding] at h
  · exact h

/-- The default session starts only enabled file entries. A host URL parser
    supplies the serialized initial fetch target; headerValue implements the
    Fetch ByteString conversion. The token callback is sampled per request. -/
def activeRoute (t : Table) (name : String) : Option Route := do
  let e ← t.lookup name
  guard e.config.active
  e.config.route

structure Send where
  destination : String
  provider : String
  authorization : String
  deriving Repr, DecidableEq

def credentialSend (parseUrl : String → Option String) (route : Route) (token : Option String)
    (aborted : Bool) : Option Send := do
  let dest ← parseUrl route.url
  let key ← token
  guard (!key.isEmpty)
  let header ← FilesTransport.headerValue (Pure.mcBearer key)
  guard (!aborted)
  return ⟨dest,route.provider,header⟩

def request (t : Table) (name : String) (parseUrl read : String → Option String) (cancel : Bool) : Option Send := do
  let route ← activeRoute t name
  credentialSend parseUrl route (read route.provider) cancel

theorem request_authority (trusted : Bool) (global project : List Row) (name : String)
    (parseUrl read : String → Option String) (cancel : Bool) (s : Send)
    (sent : request (load trusted global project) name parseUrl read cancel = some s) :
    ∃ route row key, row ∈ global ∧ row.name = name ∧ row.valid = true ∧ row.value.route = some route ∧
      binding (global.foldl (step false) empty) name = some route ∧
      parseUrl route.url = some s.destination ∧ route.provider = s.provider ∧
      read s.provider = some key ∧ key.isEmpty = false ∧
      FilesTransport.headerValue (Pure.mcBearer key) = some s.authorization ∧ cancel = false := by
  let t := load trusted global project
  change request t name parseUrl read cancel = some s at sent
  cases entry : t.lookup name with
  | none => simp [request,activeRoute,entry] at sent
  | some e =>
    cases enabled : e.config.active <;> cases r : e.config.route <;>
      simp [request,activeRoute,entry,enabled,guard,r] at sent
    rename_i route
    have bound : binding t name = some route := by simp [binding,entry,r]
    obtain ⟨base,row,mem,n,v,source⟩ := file_provider_origin _ _ _ _ _ bound
    cases url : parseUrl route.url <;> cases key : read route.provider <;>
      simp [credentialSend,url,key,guard] at sent
    rename_i dest raw
    by_cases blank : raw = "" <;> cases limited : FilesTransport.headerValue (Pure.mcBearer raw) <;> cases cancel <;>
      simp [blank,limited] at sent
    subst s
    exact ⟨route,row,raw,mem,n,v,source,base,url,rfl,key,by simpa using blank,limited,rfl⟩

/-- ModelRegistry.getApiKeyForProvider extracts only auth.apiKey. An absent
    field remains distinct from an empty string until Headers are built. -/
inductive RegistryReply where
  | failed | missing | found (apiKey : Option String) (headers : List (String × String))

def registryKey : RegistryReply → Option String
  | .found key _ => key
  | .failed | .missing => none

def registryRequest (t : Table) (name : String) (parseUrl : String → Option String)
    (getAuth : String → RegistryReply) (cancel : Bool) :=
  request t name parseUrl (fun id => registryKey (getAuth id)) cancel

theorem registry_request_origin (trusted : Bool) (global project : List Row) (name : String)
    (parseUrl : String → Option String) (getAuth : String → RegistryReply) (cancel : Bool) (s : Send)
    (sent : registryRequest (load trusted global project) name parseUrl getAuth cancel = some s) :
    ∃ row route key headers, row ∈ global ∧ row.name = name ∧ row.valid = true ∧ row.value.route = some route ∧
      binding (global.foldl (step false) empty) name = some route ∧
      route.provider = s.provider ∧ parseUrl route.url = some s.destination ∧
      getAuth s.provider = .found (some key) headers ∧ key.isEmpty = false ∧
      FilesTransport.headerValue (Pure.mcBearer key) = some s.authorization ∧ cancel = false := by
  obtain ⟨route,row,key,mem,n,ok,v,base,url,owner,ret,nonempty,header,live⟩ := request_authority _ _ _ _ _ _ _ _ sent
  cases reply : getAuth s.provider <;> simp [reply,registryKey] at ret
  rename_i h
  exact ⟨row,route,key,h,mem,n,ok,v,base,owner,url,by rw [ret],nonempty,header,live⟩

theorem file_http_request (trusted : Bool) (global project : List Row) (name : String)
    (parseUrl : String → Option String) (getAuth : String → RegistryReply) (cancel : Bool) (s : Send)
    (sent : registryRequest (load trusted global project) name parseUrl getAuth cancel = some s) :
    ∃ row route, row ∈ global ∧ row.name = name ∧ row.value.route = some route ∧
      route.provider = s.provider ∧ parseUrl route.url = some s.destination ∧
      ∀ scheme host, row.httpAuth = some (scheme,host) →
        scheme = "https:" ∨ (scheme = "http:" ∧ (host = "localhost" ∨ host = "127.0.0.1" ∨ host = "[::1]")) := by
  obtain ⟨row,route,_,_,mem,n,ok,v,_,owner,url,_⟩ := registry_request_origin _ _ _ _ _ _ _ _ sent
  exact ⟨row,route,mem,n,v,owner,url,fun a b => validated_http_recipient row a b ok⟩

/-- The close branch reads lastToken only for an open, started transport
    with a session ID. Samples are ordered by completion of the token await,
    including calls that later failed a header check or observed cancellation. -/
def closing (route : Route) (parseUrl : String → Option String) (started closed : Bool)
    (sessionId : Option String) (samples : List RegistryReply) : Option Send :=
  if started && !closed && !(sessionId.getD "").isEmpty then
    credentialSend parseUrl route (samples.getLast?.bind registryKey) false
  else none

theorem close_uses_latest (route : Route) (parseUrl : String → Option String) (started closed : Bool)
    (sid : Option String) (samples : List RegistryReply) (s : Send)
    (sent : closing route parseUrl started closed sid samples = some s) :
    started = true ∧ closed = false ∧ (sid.getD "").isEmpty = false ∧
    ∃ pre key headers, samples = pre ++ [.found (some key) headers] ∧
      key.isEmpty = false ∧ route.provider = s.provider ∧ parseUrl route.url = some s.destination ∧
      FilesTransport.headerValue (Pure.mcBearer key) = some s.authorization := by
  unfold closing at sent
  split at sent
  next live =>
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at live
    obtain ⟨⟨start,openNow⟩,hasId⟩ := live
    refine ⟨start,openNow,hasId,?_⟩
    cases l : samples.getLast? with
    | none => simp [credentialSend,l] at sent
    | some reply =>
      obtain ⟨pre,h⟩ := List.getLast?_eq_some_iff.mp l
      cases reply with
      | failed | missing => simp [credentialSend,l,registryKey] at sent
      | found api headers =>
        cases api with
        | none => simp [credentialSend,l,registryKey] at sent
        | some raw =>
          cases u : parseUrl route.url <;> by_cases blank : raw = "" <;>
            cases b : FilesTransport.headerValue (Pure.mcBearer raw) <;>
            simp [credentialSend,l,registryKey,u,guard,blank,b] at sent
          subst s
          exact ⟨pre,raw,headers,h,by simpa using blank,rfl,rfl,b⟩
  next => contradiction

/-- Keep the originally constructed connection throughout this history. Its
    provider callback is bound to that route even when the config files change. -/
theorem file_close_origin (trusted : Bool) (global project : List Row) (name : String) (route : Route)
    (selected : activeRoute (load trusted global project) name = some route)
    (parseUrl : String → Option String) (started closed : Bool) (sid : Option String)
    (samples : List RegistryReply) (s : Send)
    (sent : closing route parseUrl started closed sid samples = some s) :
    ∃ row pre key headers, row ∈ global ∧ row.name = name ∧ row.valid = true ∧ row.value.route = some route ∧
      samples = pre ++ [.found (some key) headers] ∧ route.provider = s.provider ∧
      parseUrl route.url = some s.destination ∧ FilesTransport.headerValue (Pure.mcBearer key) = some s.authorization := by
  have bound : binding (load trusted global project) name = some route := by
    cases e : (load trusted global project).lookup name with
    | none => simp [activeRoute,e] at selected
    | some v => cases a : v.config.active <;> simp [activeRoute,e,a,guard] at selected
                simp [binding,e,selected]
  obtain ⟨_,row,mem,n,ok,v⟩ := file_provider_origin _ _ _ _ _ bound
  obtain ⟨_,_,_,pre,key,headers,h,_,owner,url,auth⟩ := close_uses_latest _ _ _ _ _ _ _ sent
  exact ⟨row,pre,key,headers,mem,n,ok,v,h,owner,url,auth⟩

end HarnessSecurity.PiMcpAuthority
