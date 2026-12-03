import Authorization
import CatalogData
import «CatalogProgram.types»

namespace HarnessSecurity.ModelListing
open Authorization Pure Lean

inductive Route | key | account deriving DecidableEq
def kind : Route → String | .key => catalogKeyKind | .account => catalogAccountKind
def endpoint (origin : String) := origin ++ catalogPath

/-- origin is the serialized WHATWG HTTP(S) origin of the configuration used
to request a view. The credential callback takes its own configuration snapshot. -/
def configured (r : Route) (origin : String) (builtin : Bool) : Option String :=
  if r = .account || catalogKeyEnabled origin catalogDefaultOrigin builtin then some (endpoint origin) else none

def requestAt (r : Route) (url : String) : Request :=
  ⟨.absolute url,kind r,"",if r = .key then catalogKeyAccepts else catalogAccountAccepts,
    if r = .key then catalogKeyHeaders.toList else ["authorization"]⟩

abbrev request (r : Route) (origin : String) := requestAt r (endpoint origin)

def grantAt (r : Route) (url : String) (parse : String → Option Url) (c : Connection) (s : Stores) :=
  authorize parse (fun _ => some c) (requestAt r url) s

abbrev grant (r : Route) (origin : String) := grantAt r (endpoint origin)

structure Http where
  url : String
  verb : String
  redirect : String
  headers : Json
  deriving BEq

def wire (origin : String) (attr : Headers) (issued : Issued) : Http :=
  ⟨endpoint origin,catalogMethod,catalogRedirect,CatalogData.headers attr issued.headers⟩

structure Cache where
  scope : Option String := none
  generation : Nat := 0
  busy : Option Nat := none
  listing : Option Nat := none
  settled : Bool := false
  failing : Bool := false
  closed : Bool := false
  deriving DecidableEq, Repr

/-- Integer increments starting at zero under JavaScript Number addition. -/
def bump (n : Nat) := min (n+1) (2^53)

def rescope (s : Cache) (scope : Option String) : Cache :=
  {scope, generation := bump s.generation, closed := s.closed}

def align (s : Cache) (scope : Option String) :=
  if s.scope = scope then s else rescope s scope

def eligible (s : Cache) (age maxAge : Int) := s.busy.isNone && (!s.settled || catalogDue age maxAge)

/-- job is the identity of a fresh run Promise. Signature reproduces URL + LF
+ hex digest. The theorem about authorized HTTP recipients needs no injectivity
assumption about either the header serializer or the hash. -/
def view (s : Cache) (origin : String) (approved : Authorization.Reply Issued)
    (digest : Headers → String) (attr : Headers) (job : Nat) (age maxAge : Int) (aborted : Bool) :
    Cache × Option Http :=
  if aborted || s.closed then (s,none) else
  match approved with
  | .failed _ => (s,none)
  | .absent => (align s none,none)
  | .grant g =>
    let next := align s (some (endpoint origin ++ "\n" ++ digest g.headers))
    if eligible next age maxAge then
      ({next with generation := bump next.generation,busy := some job},some (wire origin attr g))
    else (next,none)

def complete (s : Cache) (saved : Nat) (value : Option Nat) :=
  if catalogObsolete saved s.generation then s else
  {s with listing := value.orElse (fun _ => s.listing), settled := true, failing := value.isNone}

def cleanup (s : Cache) (job : Nat) := if s.busy = some job then {s with busy := none} else s

def dispose (s : Cache) := {s with generation := bump s.generation, closed := true}

theorem stock_settings (origin : String) (builtin : Bool) :
    configured .account origin builtin = some (origin ++ "/models") ∧
    (configured .key origin builtin = some (origin ++ "/models") ↔
      origin = "https://api.deepseek.com" ∧ builtin = true) := by
  simp [configured,endpoint,catalogPath,catalogKeyEnabled,catalogDefaultOrigin]
  grind

theorem sent_iff (s : Cache) (origin : String) (reply : Authorization.Reply Issued)
    (digest : Headers → String) (attr : Headers) (job : Nat) (age maxAge : Int) (aborted : Bool) (h : Http) :
    (view s origin reply digest attr job age maxAge aborted).2 = some h ↔
      aborted = false ∧ s.closed = false ∧ ∃ g, reply = .grant g ∧
      eligible (align s (some (endpoint origin ++ "\n" ++ digest g.headers))) age maxAge = true ∧ h = wire origin attr g := by
  cases aborted <;> cases shut : s.closed <;> cases reply <;> simp [view,shut]
  split <;> grind

theorem authorized_recipient (s : Cache) (r : Route) (origin : String) (parse : String → Option Url)
    (c : Connection) (stores : Stores) (digest : Headers → String) (attr : Headers)
    (job : Nat) (age maxAge : Int) (aborted : Bool) (h : Http)
    (sent : (view s origin (grant r origin parse c stores).outcome digest attr job age maxAge aborted).2 = some h) :
    ∃ g base u, (grant r origin parse c stores).outcome = .grant g ∧ g.target.kind = kind r ∧
      h.url = origin ++ "/models" ∧ h.url = g.target.endpoint ∧ parse h.url = some u ∧
      parse c.base = some base ∧ u.origin = base.origin ∧ u.username = "" ∧ u.password = "" ∧
      h.verb = "GET" ∧ h.redirect = "error" ∧ h.headers = CatalogData.headers attr g.headers := by
  obtain ⟨_,_,g,issued,_,rfl⟩ := (sent_iff ..).mp sent
  obtain ⟨_,allowed,ep,conn,base,u,hc,bc,uc,equal,_,user,pw⟩ :=
    absolute_release parse (fun _ => some c) (request r origin) stores (endpoint origin) rfl g issued
  have who : g.target.kind = kind r := by
    cases r <;> simpa [request,requestAt,kind,catalogKeyAccepts,catalogAccountAccepts,catalogKeyKind,catalogAccountKind] using allowed
  cases hc
  exact ⟨g,base,u,issued,who,rfl,ep.symm,uc,bc,equal,user,pw,rfl,rfl,rfl⟩

private theorem binding_identity (parse : String → Option Url) (url k : String) (c : Connection) (b : Bound)
    (h : bind parse (.absolute url) k (some c) = some (.bound b)) :
    b.kind = k ∧ b.reference = c.reference := by
  cases base : parse c.base <;> cases target : parse url <;> simp [Authorization.bind,base,target] at h
  rw [← h.2]
  exact ⟨rfl,rfl⟩

theorem foreign_snapshot_no_read (r : Route) (parse : String → Option Url) (origin : String)
    (c : Connection) (stores : Stores) (base target : Url) (bc : parse c.base = some base)
    (tc : parse (endpoint origin) = some target) (different : target.origin ≠ base.origin) :
    grant r origin parse c stores = ⟨[],.absent⟩ := by
  have refused : dshRefuseDestination target.origin base.origin target.username target.password = true := by
    simp [dshRefuseDestination,different]
  have miss (k : String) : Authorization.bind parse (request r origin).destination k (some c) = none := by
    simp [request,requestAt,Authorization.bind,bc,tc,refused]
  simp [grant,grantAt,authorize,candidates,miss,choose]

theorem key_header_from_storeAt (parse : String → Option Url) (url : String) (c : Connection)
    (stores : Stores) (g : Issued) (ok : (grantAt .key url parse c stores).outcome = .grant g) :
    ∃ key, stores.key c.reference = .grant key ∧ validKey key = true ∧
      g.headers = [("x-api-key",key)] := by
  obtain ⟨k,mem,bound,issued⟩ := issued_binding _ _ _ _ _ ok
  have tag : k = "api-key" := by simpa [request,requestAt,catalogKeyAccepts] using mem
  obtain ⟨who,ref⟩ := binding_identity _ _ _ _ _ bound
  obtain ⟨key,read,legal,headers⟩ := key_header_scope _ _ _ _ (who.trans tag) _ issued
  exact ⟨key,ref ▸ read,legal,by exact headers⟩

theorem account_header_from_storeAt (parse : String → Option Url) (url : String) (c : Connection)
    (stores : Stores) (g : Issued) (ok : (grantAt .account url parse c stores).outcome = .grant g) :
    ∃ token target, stores.account.record = .grant token ∧ parse g.target.endpoint = some target ∧
      target.origin = stores.account.inference ∧ target.username = "" ∧ target.password = "" ∧
      token.token.startsWith authMockPrefix = false ∧
      authIssuerDenied stores.account.inference token.issuer.hostname token.issuer.origin stores.account.platform = false ∧
      g.headers = [("x-dsh-auth-token",token.token)] := by
  obtain ⟨k,mem,bound,issued⟩ := issued_binding _ _ _ _ _ ok
  have tag : k = "account" := by simpa [request,requestAt,catalogAccountAccepts] using mem
  obtain ⟨who,_⟩ := binding_identity _ _ _ _ _ bound
  obtain ⟨u,t,uh,org,user,pw,record,prefixOk,issuer,headers⟩ :=
    account_release _ _ _ _ (who.trans tag) _ issued
  exact ⟨t,u,record,uh,org,user,pw,prefixOk,issuer,headers⟩

theorem key_header_from_store (parse : String → Option Url) (origin : String) (c : Connection)
    (stores : Stores) (g : Issued) (ok : (grant .key origin parse c stores).outcome = .grant g) :
    ∃ key, stores.key c.reference = .grant key ∧ validKey key = true ∧
      g.headers = [("x-api-key",key)] := key_header_from_storeAt parse (endpoint origin) c stores g ok

theorem account_header_from_store (parse : String → Option Url) (origin : String) (c : Connection)
    (stores : Stores) (g : Issued) (ok : (grant .account origin parse c stores).outcome = .grant g) :
    ∃ token target, stores.account.record = .grant token ∧ parse g.target.endpoint = some target ∧
      target.origin = stores.account.inference ∧ target.username = "" ∧ target.password = "" ∧
      token.token.startsWith authMockPrefix = false ∧
      authIssuerDenied stores.account.inference token.issuer.hostname token.issuer.origin stores.account.platform = false ∧
      g.headers = [("x-dsh-auth-token",token.token)] := account_header_from_storeAt parse (endpoint origin) c stores g ok

theorem default_key_request (s : Cache) (parse : String → Option Url) (c : Connection)
    (stores : Stores) (digest : Headers → String) (job : Nat) (age maxAge : Int) (aborted : Bool)
    (h : Http) (sent : (view s catalogDefaultOrigin (grant .key catalogDefaultOrigin parse c stores).outcome
      digest [(catalogAgentKey,catalogAgent)] job age maxAge aborted).2 = some h) :
    ∃ key, stores.key c.reference = .grant key ∧ validKey key = true ∧
      h = ⟨"https://api.deepseek.com/models","GET","error",
      Json.mkObj [("user-agent",toJson catalogAgent),("accept",toJson "application/json"),("x-api-key",toJson key)]⟩ := by
  obtain ⟨_,_,g,hit,_,rfl⟩ := (sent_iff ..).mp sent
  obtain ⟨key,read,valid,hdr⟩ := key_header_from_storeAt _ _ _ _ _ hit
  exact ⟨key,read,valid,by simp only [wire,hdr]; rfl⟩

theorem default_account_request (s : Cache) (parse : String → Option Url) (c : Connection)
    (stores : Stores) (digest : Headers → String) (job : Nat) (age maxAge : Int) (aborted : Bool)
    (h : Http) (sent : (view s catalogDefaultOrigin (grant .account catalogDefaultOrigin parse c stores).outcome
      digest [(catalogAgentKey,catalogAgent)] job age maxAge aborted).2 = some h) :
    ∃ t, stores.account.record = .grant t ∧ h = ⟨"https://api.deepseek.com/models","GET","error",
      Json.mkObj [("user-agent",toJson catalogAgent),("accept",toJson "application/json"),("x-dsh-auth-token",toJson t.token)]⟩ := by
  obtain ⟨_,_,g,hit,_,rfl⟩ := (sent_iff ..).mp sent
  obtain ⟨t,_,read,_,_,_,_,_,_,hdr⟩ := account_header_from_storeAt _ _ _ _ _ hit
  exact ⟨t,read,by simp only [wire,hdr]; rfl⟩

/-- The HTTP Fetch redirect-mode switch, restricted to the application's error
mode. Other modes and all lower-layer networking are external to this proof. -/
def redirectStep (mode : String) (status : Nat) (_location : Option String) :
    Option (List String) :=
  if [301,302,303,307,308].contains status then
    if mode = "error" then some [] else none
  else some []

theorem no_redirect_hop (s : Cache) (origin : String) (g : Authorization.Reply Issued)
    (digest : Headers → String) (attr : Headers) (job : Nat) (age maxAge : Int) (aborted : Bool)
    (h : Http) (sent : (view s origin g digest attr job age maxAge aborted).2 = some h)
    (status : Nat) (location : Option String) : redirectStep h.redirect status location = some [] := by
  obtain ⟨_,_,issued,_,_,rfl⟩ := (sent_iff ..).mp sent
  simp [wire,catalogRedirect,redirectStep]

theorem changed_scope_clears (s : Cache) (scope : Option String) (h : s.scope ≠ scope) :
    (align s scope).listing = none ∧ (align s scope).busy = none ∧ (align s scope).settled = false := by
  simp [align,rescope,h]

theorem pending_same_scope_no_send (s : Cache) (origin : String) (g : Issued)
    (digest : Headers → String) (attr : Headers) (job existing : Nat) (age maxAge : Int) (aborted : Bool)
    (same : s.scope = some (endpoint origin ++ "\n" ++ digest g.headers)) (active : s.busy = some existing) :
    view s origin (.grant g) digest attr job age maxAge aborted = (s,none) := by
  cases aborted <;> cases h : s.closed <;> simp [view,h,align,same,eligible,active]

theorem obsolete_settlement (s : Cache) (saved : Nat) (value : Option Nat) (h : saved ≠ s.generation) :
    complete s saved value = s := by simp [complete,catalogObsolete,h]

theorem failure_retains (s : Cache) (saved : Nat) : (complete s saved none).listing = s.listing := by
  unfold complete; split <;> rfl

theorem cleanup_owns_promise (s : Cache) (job : Nat) (different : s.busy ≠ some job) :
    cleanup s job = s := by simp [cleanup,different]

/-- An ordered sequence of lookup resumptions and promise callbacks. Age and
credential state are sampled at their source reads. Each callback has its own
saved generation and promise identity. Calls to view may overlap while waiting. -/
structure Access where
  route : Route
  origin : String
  connection : Connection
  stores : Stores
  job : Nat
  age : Int
  maxAge : Int
  aborted : Bool
inductive Action
  | access (a : Access) | finish (saved : Nat) (answer : Option Nat)
  | clean (job : Nat) | invalidate | close

def single (parse : String → Option Url) (digest : Headers → String) (attr : Headers)
    (s : Cache) : Action → Cache × Option Http
  | .access a => view s a.origin (grant a.route a.origin parse a.connection a.stores).outcome
      digest attr a.job a.age a.maxAge a.aborted
  | .finish saved v => (complete s saved v,none)
  | .clean j => (cleanup s j,none)
  | .invalidate => (rescope s s.scope,none)
  | .close => (dispose s,none)

def run (parse : String → Option Url) (digest : Headers → String) (attr : Headers)
    (s : Cache) : List Action → Cache × List Http
  | [] => (s,[])
  | e :: es =>
    let step := single parse digest attr s e
    let tail := run parse digest attr step.1 es
    (tail.1,step.2.toList ++ tail.2)

theorem disposed_no_sends (parse : String → Option Url) (digest : Headers → String) (attr : Headers)
    (s : Cache) (events : List Action) (closed : s.closed = true) :
    (run parse digest attr s events).1.closed = true ∧ (run parse digest attr s events).2 = [] := by
  induction events generalizing s with
  | nil => exact ⟨closed,rfl⟩
  | cons e es ih =>
    have next : (single parse digest attr s e).1.closed = true ∧ (single parse digest attr s e).2 = none := by
      cases e with
      | access a => simp [single,view,closed]
      | finish saved answer => simp only [single,complete]; split <;> simp [closed]
      | clean job => simp only [single,cleanup]; split <;> simp [closed]
      | invalidate => simp [single,rescope,closed]
      | close => simp [single,dispose]
    simpa [run,next.2] using ih _ next.1

theorem sends_have_grants (parse : String → Option Url) (digest : Headers → String) (attr : Headers)
    (s : Cache) (trace : List Action) (h : Http) (member : h ∈ (run parse digest attr s trace).2) :
    ∃ a g base target, Action.access a ∈ trace ∧ (grant a.route a.origin parse a.connection a.stores).outcome = .grant g ∧
      g.target.kind = kind a.route ∧ h.url = g.target.endpoint ∧ parse a.connection.base = some base ∧
      parse h.url = some target ∧ target.origin = base.origin ∧ target.username = "" ∧ target.password = "" ∧
      h.url = a.origin ++ "/models" ∧ h.verb = "GET" ∧ h.redirect = "error" ∧ h.headers = CatalogData.headers attr g.headers := by
  induction trace generalizing s with
  | nil => simp [run] at member
  | cons e es ih =>
    simp only [run,List.mem_append,Option.mem_toList] at member
    rcases member with here | later
    · cases e <;> simp only [single] at here
      case access a =>
        obtain ⟨g,base,u,issued,k,url,ep,uc,bc,origin,user,pw,verb,red,headers⟩ :=
          authorized_recipient _ _ _ _ _ _ _ _ _ _ _ _ _ here
        exact ⟨a,g,base,u,List.mem_cons_self,issued,k,ep,bc,uc,origin,user,pw,url,verb,red,headers⟩
      all_goals contradiction
    · obtain ⟨a,g,base,u,mem,rest⟩ := ih _ later
      exact ⟨a,g,base,u,List.mem_cons_of_mem _ mem,rest⟩

end HarnessSecurity.ModelListing
