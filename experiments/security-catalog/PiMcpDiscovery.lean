import PiMcpRecovery
import PiOAuthTransport
import «PiMcpDiscoveryProgram.types»

namespace HarnessSecurity.PiMcpDiscovery

/-- WHATWG projections for HTTP URLs without embedded user information. -/
structure Url where
  href : String
  origin : String
  scheme : String
  hostname : String
  port : String
  path : String
  search : String
  deriving DecidableEq, Repr
abbrev Parse := String → Option Url

structure Resource where
  resource : String
  issuers : List String
  deriving DecidableEq, Repr
structure Metadata where
  issuer : String
  token : String
  supported : List String
  deriving DecidableEq, Repr
structure Info where
  issuer : String
  metadata : Option Metadata
  resource : Option Resource
  deriving DecidableEq, Repr

/-- For a 2xx reply, doc is the actual parser's projected result. A TypeError
    during fetch or body reading is fatal also in protected-resource discovery. -/
inductive Reply (α : Type) where
  | http (status : Int) (doc : Option α)
  | typeError | otherError
  deriving Repr
def ok (n : Int) := decide (200 ≤ n ∧ n < 300)
def trim (s : String) := if s.endsWith "/" then (s.dropEnd 1).toString else s
def slash (s : String) := if s.endsWith "/" then s else s ++ "/"
def safe (u : Url) := !(Pure.mdRefused u.scheme (Pure.mdLoopback u.hostname))

structure Result (α : Type) where
  gets : List String
  value : Option α
  deriving Repr

def protectedDoc (server : Url) (explicit : Option Url) (reply : String → Reply Resource) :
    Result (Option Resource) := Id.run do
  let first := explicit.map (·.href) |>.getD (server.origin ++ Pure.mdResource0 (trim server.path))
  let answer := reply first
  let retry := match answer with
    | .http n _ => explicit.isNone && server.path != "/" && Pure.mdMiss n
    | _ => false
  let last := server.origin ++ Pure.mdResource1
  let observed := if retry then [first,last] else [first]
  match (if retry then reply last else answer) with
  | .typeError => return ⟨observed,none⟩
  | .otherError => return ⟨observed,some none⟩
  | .http n doc => return ⟨observed,some (if ok n then doc else none)⟩

def candidates (u : Url) : List String :=
  let p := trim u.path
  [u.origin ++ Pure.mdCandidate0 p,u.origin ++ Pure.mdCandidate1 p] ++
    (if p.isEmpty then [] else [u.origin ++ Pure.mdCandidate2 p])

def scan (issuer : String) (answer : String → Reply Metadata) : List String → Result (Option Metadata)
  | [] => ⟨[],some none⟩
  | u :: rest => match answer u with
    | .http n data =>
      if ok n then ⟨[u], data.bind (fun m => if trim m.issuer = trim issuer then some (some m) else none)⟩
      else if Pure.mdMiss n then let r := scan issuer answer rest; ⟨u :: r.gets,r.value⟩
      else ⟨[u],none⟩
    | _ => ⟨[u],none⟩

theorem scanned_issuer (issuer : String) (answer : String → Reply Metadata) (urls : List String) (m : Metadata)
    (found : (scan issuer answer urls).value = some (some m)) :
    trim m.issuer = trim issuer ∧ ∃ u ∈ urls, ∃ n, answer u = .http n (some m) ∧ ok n = true := by
  induction urls with
  | nil => simp [scan] at found
  | cons u rest ih =>
    cases a : answer u with
    | http n payload =>
      cases b : ok n
      · cases miss : Pure.mdMiss n <;> simp [scan,a,b,miss] at found
        obtain ⟨eqn,src,mem,w⟩ := ih found
        exact ⟨eqn,src,List.mem_cons_of_mem _ mem,w⟩
      · cases payload with
        | none => simp [scan,a,b] at found
        | some doc =>
          by_cases eqn : trim doc.issuer = trim issuer <;> simp [scan,a,b,eqn] at found
          subst doc
          exact ⟨eqn,u,by simp,n,a,b⟩
    | _ => simp [scan,a] at found

/-- Exhausting well-known locations is distinct from encountering a malformed
    2xx document, issuer mismatch, or hard HTTP error. Only misses advance. -/
theorem scan_absent_iff (issuer : String) (answer : String → Reply Metadata) (urls : List String) :
    (scan issuer answer urls).value = some none ↔ ∀ u ∈ urls, ∃ n m,
      answer u = .http n m ∧ ok n = false ∧ Pure.mdMiss n = true := by
  induction urls with
  | nil => simp [scan]
  | cons u rest ih =>
    rw [List.forall_mem_cons]
    cases a : answer u with
    | http n payload =>
      cases b : ok n
      · cases miss : Pure.mdMiss n <;> simp [scan,a,b,miss,ih]
      · cases payload with
        | none => simp [scan,a,b]
        | some doc =>
          by_cases same : trim doc.issuer = trim issuer <;> simp [scan,a,b,same]
    | _ => simp [scan,a]

/-- The explicit server metadata setting preempts cache; otherwise a cached
    issuer can carry its own metadata or trigger ordinary well-known discovery. -/
def ordinary (parse : Parse) (reply : String → Reply Metadata) (issuer : String)
    (r : Option Resource) : Result Info :=
  match parse issuer with
  | none => ⟨[],none⟩
  | some url =>
    let s := scan issuer reply (candidates url)
    ⟨s.gets,s.value.map fun m => ⟨issuer,m,r⟩⟩

def discover (parse : Parse) (server : Url) (hint configured : Option Url) (cache : Option Info)
    (rr : String → Reply Resource) (ar : String → Reply Metadata) : Result Info := Id.run do
  if let some url := configured then
    if !safe url then return ⟨[],none⟩
  else if let some c := cache then
    if !c.issuer.isEmpty then
      if c.metadata.isSome then return ⟨[],some c⟩
      return ordinary parse ar c.issuer c.resource
  let resource := protectedDoc server hint rr
  let some r := resource.value | return ⟨resource.gets,none⟩
  if let some url := configured then
    let m := match ar url.href with
      | .http n value => if ok n then value else none
      | _ => none
    return ⟨resource.gets ++ [url.href],m.map fun doc => ⟨doc.issuer,some doc,r⟩⟩
  let issuer := (r.bind fun d => d.issuers.head?).getD (server.origin ++ "/")
  let s := ordinary parse ar issuer r
  return ⟨resource.gets ++ s.gets,s.value⟩

theorem full_cache_reused (parse server hint rr ar) (c : Info) (m : Metadata)
    (issuer : c.issuer.isEmpty = false) (full : c.metadata = some m) :
    discover parse server hint none (some c) rr ar = ⟨[],some c⟩ := by
  simp [discover,issuer,full]

theorem configured_ignores_cache (parse server hint document rr ar x y) :
    discover parse server hint (some document) x rr ar = discover parse server hint (some document) y rr ar := rfl

def audience (parse : Parse) (server : Url) : Option Resource → Option (Option String)
  | none => some none
  | some doc => do
    let u ← parse doc.resource
    if u.origin = server.origin ∧ (slash server.path).startsWith (slash u.path) = true then
      some (some doc.resource) else none

def endpointName (parse : Parse) (i : Info) : Option String :=
  match i.metadata with
    | some m => some m.token
    | none => (parse i.issuer).map fun u => u.origin ++ Pure.mdToken0
def endpoint (parse : Parse) (i : Info) : Option Url := do
  let raw ← endpointName parse i
  let u ← parse raw
  if safe u = true ∧ Pure.mdHttp u.scheme = true then some u else none

structure Request where
  url : Url
  resource : Option String
  grant : String
  deriving DecidableEq, Repr

/-- First HTTP POST after client auth and form construction have succeeded. -/
def post (parse : Parse) (server : Url) (info : Option Info) (grant : Option String) : Option Request := do
  let i ← info
  let r ← audience parse server i.resource
  let u ← endpoint parse i
  return ⟨u,r,← grant⟩

theorem ordinary_metadata_source (parse reply issuer resource i m)
    (chosen : (ordinary parse reply issuer resource).value = some i) (has : i.metadata = some m) :
    i.issuer = issuer ∧ trim m.issuer = trim issuer ∧ ∃ u, parse issuer = some u ∧
      ∃ src ∈ candidates u, ∃ n, reply src = .http n (some m) ∧ ok n = true := by
  cases p : parse issuer with
  | none => simp [ordinary,p] at chosen
  | some u =>
    cases s : (scan issuer reply (candidates u)).value with
    | none => simp [ordinary,p,s] at chosen
    | some value =>
      simp [ordinary,p,s] at chosen
      subst i
      change value = some m at has
      subst value
      obtain ⟨e,h⟩ := scanned_issuer _ _ _ _ s
      exact ⟨rfl,e,u,rfl,h⟩

theorem audience_bound (parse server doc r) (sent : audience parse server (some doc) = some r) :
    r = some doc.resource ∧ ∃ u, parse doc.resource = some u ∧ u.origin = server.origin ∧
      (slash server.path).startsWith (slash u.path) = true := by
  simp only [audience,Option.bind_eq_bind,Option.bind_eq_some_iff] at sent
  obtain ⟨u,p,h⟩ := sent
  split at h
  · rename_i bound
    exact ⟨(Option.some.inj h).symm,u,p,bound⟩
  · contradiction

theorem endpoint_bound (parse i u) (sent : endpoint parse i = some u) :
    (u.scheme = "https:" ∨ Pure.mdLoopback u.hostname = true) ∧ Pure.mdHttp u.scheme = true ∧
    (match i.metadata with
     | some m => parse m.token = some u
     | none => ∃ auth, parse i.issuer = some auth ∧ parse (auth.origin ++ Pure.mdToken0) = some u) := by
  unfold endpoint at sent
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at sent
  obtain ⟨raw,fromRaw,url,parsed,h⟩ := sent
  split at h
  · rename_i valid
    cases h
    obtain ⟨s,http⟩ := valid
    have secure : u.scheme = "https:" ∨ Pure.mdLoopback u.hostname = true := by
      by_cases https : u.scheme = "https:"
      · exact Or.inl https
      · exact Or.inr (by simpa [safe,Pure.mdRefused,https] using s)
    refine ⟨secure,http,?_⟩
    cases m : i.metadata with
    | some doc =>
      simp [endpointName,m] at fromRaw
      simpa [fromRaw] using parsed
    | none =>
      simp [endpointName,m] at fromRaw
      obtain ⟨auth,p,rfl⟩ := fromRaw
      exact ⟨auth,p,parsed⟩
  · contradiction

theorem post_origin (parse server info grant req) (sent : post parse server info grant = some req) :
    ∃ i, info = some i ∧ audience parse server i.resource = some req.resource ∧
      endpoint parse i = some req.url ∧ grant = some req.grant := by
  simp only [post,Option.bind_eq_bind,Option.bind_eq_some_iff] at sent
  obtain ⟨i,hi,r,hr,u,hu,g,hg,result⟩ := sent
  cases result
  exact ⟨i,hi,hr,hu,hg⟩

/-- Compose the actual retry credential lookup with first HTTP recipient selection. -/
theorem retry_post_origin (parse : Parse) (server : Url) (info : Option Info) (name : String) (configured document clientDisk tokenDisk req)
    (sent : post parse server info
      ((PiMcpRecovery.retryGrant server.href (PiMcpOAuthStore.keys name server.href) configured document clientDisk tokenDisk).bind fun v =>
        match v with | .str s => some s | _ => none) = some req) :
    (∃ i, info = some i ∧ audience parse server i.resource = some req.resource ∧ endpoint parse i = some req.url) ∧
    ((PiMcpRecovery.row server.href (PiMcpOAuthStore.keys name server.href) tokenDisk).get "tokens").get "refresh_token" = .str req.grant := by
  obtain ⟨i,h,a,e,g⟩ := post_origin _ _ _ _ _ sent
  refine ⟨⟨i,h,a,e⟩,?_⟩
  cases v : PiMcpRecovery.retryGrant server.href (PiMcpOAuthStore.keys name server.href) configured document clientDisk tokenDisk with
  | none => simp [v] at g
  | some value =>
    have origin := (PiMcpRecovery.retry_grant_origin _ _ _ _ _ _ _ v).1.symm
    cases value <;> simp_all

/-- Fixed deployment with no issuer override or cache: a selected metadata
    endpoint must come from discovery for the first advertised issuer, or the
    resource origin's root when the resource document advertised none. -/
theorem fresh_metadata_post (parse server hint rr ar grant req i m)
    (info : (discover parse server hint none none rr ar).value = some i)
    (has : i.metadata = some m)
    (sent : post parse server (some i) grant = some req) :
    ∃ r, (protectedDoc server hint rr).value = some r ∧
      i.issuer = (r.bind fun doc => doc.issuers.head?).getD (server.origin ++ "/") ∧
      trim m.issuer = trim i.issuer ∧ parse m.token = some req.url ∧
      ∃ baseUrl, parse i.issuer = some baseUrl ∧
        ∃ src ∈ candidates baseUrl, ∃ n, ar src = .http n (some m) ∧ ok n = true := by
  cases h : (protectedDoc server hint rr).value with
  | none => simp [discover,h] at info
  | some r =>
    simp [discover,h] at info
    obtain ⟨eqn,matchIssuer,source⟩ := ordinary_metadata_source _ _ _ _ _ _ info has
    obtain ⟨chosen,same,_,ep,_⟩ := post_origin _ _ _ _ _ sent
    cases same
    have fromDoc := (endpoint_bound _ _ _ ep).2.2
    simp only [has] at fromDoc
    refine ⟨r,rfl,eqn,?_,fromDoc,?_⟩
    · rw [eqn]; exact matchIssuer
    · rw [eqn]; exact source

private theorem ordinary_fields (parse ar issuer r i)
    (found : (ordinary parse ar issuer r).value = some i) : i.issuer = issuer ∧ i.resource = r := by
  cases p : parse issuer with
  | none => simp [ordinary,p] at found
  | some u =>
    cases e : (scan issuer ar (candidates u)).value with
    | none => simp [ordinary,p,e] at found
    | some doc =>
      simp [ordinary,p,e] at found
      subst i
      exact ⟨rfl,rfl⟩

private theorem ordinary_absence (parse ar issuer r i)
    (found : (ordinary parse ar issuer r).value = some i) (absent : i.metadata = none) :
    i.issuer = issuer ∧ ∃ u, parse issuer = some u ∧
      ∀ loc ∈ candidates u, ∃ n m, ar loc = .http n m ∧ ok n = false ∧ Pure.mdMiss n = true := by
  cases p : parse issuer with
  | none => simp [ordinary,p] at found
  | some u =>
    cases e : (scan issuer ar (candidates u)).value with
    | none => simp [ordinary,p,e] at found
    | some m =>
      simp [ordinary,p,e] at found
      subst i
      change m = none at absent
      subst m
      exact ⟨rfl,u,rfl,(scan_absent_iff ..).mp e⟩

/-- Starting with only a successful ordinary fresh token POST, account for both
    ways the recipient can be selected and the exact form audience and grant. -/
theorem fresh_recipient (parse server hint rr ar grant req)
    (sent : post parse server (discover parse server hint none none rr ar).value grant = some req) :
    ∃ r i, (protectedDoc server hint rr).value = some r ∧
      (discover parse server hint none none rr ar).value = some i ∧
      i.issuer = (r.bind fun doc => doc.issuers.head?).getD (server.origin ++ "/") ∧
      i.resource = r ∧ audience parse server r = some req.resource ∧ grant = some req.grant ∧
      (match i.metadata with
       | some m => trim m.issuer = trim i.issuer ∧ parse m.token = some req.url ∧
           ∃ u, parse i.issuer = some u ∧ ∃ loc ∈ candidates u, ∃ n, ar loc = .http n (some m) ∧ ok n = true
       | none => ∃ u, parse i.issuer = some u ∧ parse (u.origin ++ Pure.mdToken0) = some req.url ∧
           ∀ loc ∈ candidates u, ∃ n m, ar loc = .http n m ∧ ok n = false ∧ Pure.mdMiss n = true) := by
  obtain ⟨i,found,aud,ep,g⟩ := post_origin _ _ _ _ _ sent
  have resolved := found
  cases h : (protectedDoc server hint rr).value with
  | none => simp [discover,h] at resolved
  | some r =>
    simp [discover,h] at resolved
    obtain ⟨iss,res⟩ := ordinary_fields _ _ _ _ _ resolved
    rw [res] at aud
    refine ⟨r,i,rfl,found,iss,res,aud,g,?_⟩
    have recipient := (endpoint_bound _ _ _ ep).2.2
    cases m : i.metadata with
    | some doc =>
      obtain ⟨_,checked,docSource⟩ := ordinary_metadata_source _ _ _ _ _ _ resolved m
      simp only [m] at recipient
      rw [iss]
      exact ⟨checked,recipient,docSource⟩
    | none =>
      obtain ⟨_,u,pu,allMiss⟩ := ordinary_absence _ _ _ _ _ resolved m
      simp only [m,iss] at recipient
      obtain ⟨v,pv,postUrl⟩ := recipient
      rw [pu] at pv
      cases pv
      rw [iss]
      exact ⟨u,pu,postUrl,allMiss⟩

def Url.target (u : Url) : PiRedirect.Target :=
  ⟨⟨u.scheme,u.hostname,u.port⟩,u.path ++ u.search⟩

/-- Form bytes for Pi's stock client authentication methods. Basic credentials
    are in a separate header. The other methods add the client ID to the form
    and optionally a client secret. All strings here are Web IDL scalar strings. -/
inductive ClientAuth where
  | basic (header : String)
  | form (clientId : String) (secret : Option String)

def formBytes (request : Request) (auth : ClientAuth) : String :=
  let fields := [(Pure.mdGrantField,Pure.mdGrantValue),(Pure.mdRefreshField,request.grant)] ++
    request.resource.toList.map (fun r => ("resource",r)) ++
    (match auth with
     | .basic _ => []
     | .form id secret => [("client_id",id)] ++ (secret.filter (· != "")).toList.map (fun s => ("client_secret",s)))
  String.intercalate "&" (fields.map fun (k,v) => PiOAuthTransport.component k ++ "=" ++ PiOAuthTransport.component v)

def firstHop (req : Request) (auth : ClientAuth) : PiRedirect.Hop :=
  ⟨req.url.target,Pure.mdMethod,match auth with | .basic header => some header | _ => none,some (formBytes req auth)⟩

def dispatches (req : Request) (auth : ClientAuth) (replies : List PiRedirect.Reply) :=
  PiRedirect.hops (firstHop req auth) Pure.piRedirectLimit.toNat replies

/-- Exact policy obligation for the grant-bearing HTTP form on all admitted
    redirects. This is conditional on the allowed recipients of this grant. -/
theorem authorized_form_iff (req : Request) (auth : ClientAuth) (replies : List PiRedirect.Reply)
    (allowed : PiRedirect.Target → Prop) :
    (∀ dst bytes, (dst,bytes) ∈ PiOAuthTransport.formSends (dispatches req auth replies) → allowed dst) ↔
    (∀ dst ∈ PiOAuthTransport.destinations req.url.target Pure.piRedirectLimit.toNat replies, allowed dst) := by
  have exactSends := PiOAuthTransport.post_form_destinations (firstHop req auth) (formBytes req auth)
    Pure.piRedirectLimit.toNat replies rfl rfl
  unfold dispatches
  rw [exactSends]
  simp [firstHop]

end HarnessSecurity.PiMcpDiscovery
