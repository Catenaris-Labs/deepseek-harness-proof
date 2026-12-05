import LaunchCredentials
import WebEgress
import JsText
import KeyAuthorizationData
import «KeyAuthorizationProgram.types»

namespace HarnessSecurity.KeyAuthorization
open Credentials LaunchCredentials KeyAuthorizationData

/-- JavaScript trim on the code points of the input string. Lone surrogates
    are represented by their numeric values and fail the ASCII test. -/
def strip (raw : Units) := ((raw.dropWhile JsText.whitespaceCode).reverse.dropWhile JsText.whitespaceCode).reverse
def visible (n : Nat) := Pure.keyVisible n
def render (xs : Units) := String.ofList (xs.map Char.ofNat)

inductive Reason | blank | illegal deriving DecidableEq, Repr
inductive Verdict | invalid (r : Reason) | ok (value : String) deriving DecidableEq, Repr

def normalize (raw : Units) : Verdict :=
  let value := strip raw
  let tag := Pure.keyVerdict value.isEmpty (value.all visible)
  if tag = "ok" then .ok (render value)
  else .invalid (if tag = "empty" then .blank else .illegal)

theorem normalize_ok (raw : Units) (key : String) :
    normalize raw = .ok key ↔ strip raw ≠ [] ∧
      (∀ n ∈ strip raw, 33 ≤ n ∧ n ≤ 126) ∧ key = render (strip raw) := by
  have legal (xs : Units) : xs.all visible = true ↔ ∀ x ∈ xs, 33 ≤ x ∧ x ≤ 126 := by
    rw [List.all_eq_true]
    simp only [visible, Pure.keyVisible, decide_eq_true_eq]
    constructor <;> intro h x hx <;> simpa using h x hx
  rw [← legal]
  cases h : strip raw with
  | nil => simp [normalize,h,Pure.keyVerdict]
  | cons n ns =>
    cases good : (n::ns).all visible <;> simp [normalize,h,Pure.keyVerdict,good,eq_comm]

private theorem ascii_roundtrip (n : Nat) (small : n < 127) : (Char.ofNat n).toNat = n := by
  have table : ∀ i : Fin 127, (Char.ofNat i.val).toNat = i.val := by decide
  exact table ⟨n,small⟩

theorem normalized_bytes (raw : Units) (key : String) (ok : normalize raw = .ok key) :
    textUnits key = strip raw ∧ Authorization.validKey key = true := by
  obtain ⟨ne,bounds,rfl⟩ := (normalize_ok ..).1 ok
  have round : textUnits (render (strip raw)) = strip raw := by
    simp only [textUnits,render,String.toList_ofList,List.map_map]
    conv_rhs => rw [← List.map_id (strip raw)]
    apply List.map_congr_left
    intro n hn
    exact ascii_roundtrip _ (by have := bounds n hn; omega)
  refine ⟨round,?_⟩
  have notEmpty : (render (strip raw)).isEmpty = false := by
    cases hs : strip raw <;> simp_all [render]
  simp only [Authorization.validKey,notEmpty,Bool.not_false,Bool.true_and,List.all_eq_true]
  intro c hc
  have mem : c.toNat ∈ strip raw := round ▸ List.mem_map_of_mem hc
  simpa using bounds c.toNat mem

theorem invalid_iff (raw : Units) (r : Reason) :
    normalize raw = .invalid r ↔
      (strip raw = [] ∧ r = .blank) ∨ (strip raw ≠ [] ∧ (strip raw).all visible = false ∧ r = .illegal) := by
  cases h : strip raw with
  | nil => simp [normalize,h,Pure.keyVerdict,eq_comm]
  | cons n ns =>
    cases yes : (n::ns).all visible <;> simp [normalize,h,Pure.keyVerdict,yes,eq_comm]

/-- The context either supplies the local provider or no credentials service.
    A present service is authoritative, even on a miss. -/
structure Sources where
  norm : String → String
  layers : List Layer
  managed : Option Rows

def selected (s : Sources) (ref : String) : Option (String × Units) :=
  match s.managed with
  | some rows => LaunchCredentials.resolve (inputs s.norm s.layers rows ref)
  | none => ((getFrom s.norm s.layers ref LaunchCredentialData.order).filter
      (fun e => !e.value.isEmpty)).map (fun e => (e.source,e.value))

def configured (s : Sources) (ref : String) :=
  match s.managed with
  | some rows => (Credentials.describe (inputs s.norm s.layers rows ref)).configured
  | none => (getFrom s.norm s.layers ref LaunchCredentialData.order).any fun (e : LaunchCredentials.Entry) => !e.value.isEmpty

theorem configured_iff (s : Sources) (ref : String) : configured s ref = (selected s ref).isSome := by
  cases m : s.managed with
  | some rows => simpa [configured,selected,m] using (describe_matches_resolve (inputs s.norm s.layers rows ref)).2.1
  | none =>
    cases h : getFrom s.norm s.layers ref LaunchCredentialData.order with
    | none => simp [configured,selected,m,h]
    | some e => cases empty : e.value.isEmpty <;> simp [configured,selected,m,h,empty]

def Origin (s : Sources) (ref src : String) (v : Units) : Prop :=
  match s.managed with
  | some rows =>
    (src = "file" ∧ (ref,v) ∈ rows) ∨ ∃ l ∈ s.layers, v ≠ [] ∧
      ((src = "env" ∧ l.source = "process") ∨ (src = l.source ∧ l.source ∈ LaunchCredentialData.dotenvSources)) ∧
      ∃ k, (k,v) ∈ l.rows ∧ s.norm k = s.norm ref
  | none => v ≠ [] ∧ ∃ l ∈ s.layers, l.source = src ∧ ∃ k, (k,v) ∈ l.rows ∧ s.norm k = s.norm ref

theorem selected_origin (s : Sources) (ref src : String) (v : Units) (hit : selected s ref = some (src,v)) :
    Origin s ref src v := by
  cases m : s.managed with
  | some rows =>
    apply (show _ → Origin s ref src v from fun h => by simpa [Origin,m] using resolved_origin s.norm s.layers rows ref src v h)
    simpa [selected,m] using hit
  | none =>
    cases h : getFrom s.norm s.layers ref LaunchCredentialData.order with
    | none => simp [selected,m,h] at hit
    | some e =>
      simp [selected,m,h] at hit
      obtain ⟨ne,rfl,rfl⟩ := hit
      obtain ⟨_,l,mem,tag,_,orig⟩ := allowed_origin _ _ _ _ _ h
      simpa only [Origin,m] using And.intro ne (Exists.intro l ⟨mem,tag,orig⟩ : ∃ l ∈ s.layers, l.source = e.source ∧ ∃ k, (k,e.value) ∈ l.rows ∧ s.norm k = s.norm ref)

structure Fault where
  code : String
  message : String
  deriving DecidableEq, Repr

def invalid (owner ref : String) (reason : Reason) : Fault :=
  ⟨invalidCode,KeyAuthorizationData.format owner ref (match reason with
    | .blank => KeyAuthorizationData.empty ref | .illegal => illegalCharacters ref)⟩

inductive Read | none | failed (e : Fault) | rejected (r : Reason) | ready (key : String)
  deriving DecidableEq, Repr

def read (s : Sources) (failure : String → Option Fault) (ref : String) : Read := Id.run do
  if let some e := failure ref then return .failed e
  let some (_,raw) := selected s ref | return .none
  match normalize raw with
  | .ok key => return .ready key
  | .invalid why => return .rejected why

def publicFailure (owner ref : String) : Read → Option Fault
  | .failed err => some err
  | .rejected why => some (invalid owner ref why)
  | _ => none

theorem invalid_message_private (s t : Sources) (ref owner : String) (a b : Units) (sa sb : String)
    (left : selected s ref = some (sa,a)) (right : selected t ref = some (sb,b))
    (na : normalize a = .invalid why) (nb : normalize b = .invalid why) :
    publicFailure owner ref (read s (fun _ => none) ref) = some (invalid owner ref why) ∧
    publicFailure owner ref (read t (fun _ => none) ref) = some (invalid owner ref why) := by
  simp [read,publicFailure,left,right,na,nb]

def reply : Read → Authorization.Reply String
  | .none => .absent
  | .failed e => .failed e.code
  | .rejected _ => .failed invalidCode
  | .ready key => .grant key

def stores (s : Sources) (error : String → Option Fault) (base : Authorization.Stores) : Authorization.Stores :=
  {base with key := fun ref => reply (read s error ref)}

theorem granted_raw (s : Sources) (failure : String → Option Fault) (ref key : String)
    (hit : reply (read s failure ref) = .grant key) :
    failure ref = none ∧ ∃ src raw, selected s ref = some (src,raw) ∧ Origin s ref src raw ∧
      normalize raw = .ok key ∧ textUnits key = strip raw := by
  cases f : failure ref with
  | some e => simp [read,reply,f] at hit
  | none =>
    cases h : selected s ref with
    | none => simp [read,reply,f,h] at hit
    | some p =>
      rcases p with ⟨src,raw⟩
      cases n : normalize raw with
      | invalid _ => simp [read,reply,f,h,n] at hit
      | ok k =>
        simp [read,reply,f,h,n] at hit
        subst key
        exact ⟨rfl,src,raw,rfl,selected_origin _ _ _ _ h,n,(normalized_bytes _ _ n).1⟩

def release (b : Authorization.Bound) (headers : List String) : Read → Authorization.Reply Authorization.Issued
  | .ready key => .grant ⟨b,headers.eraseDups.map fun n => (n,Pure.authKeyHeader n key)⟩
  | .none => .absent
  | .failed err => .failed err.code
  | .rejected _ => .failed invalidCode

theorem candidate_exact (parse : String → Option Authorization.Url) (r : Authorization.Request) (s : Sources)
    (err : String → Option Fault) (base : Authorization.Stores) (b : Authorization.Bound) (kind : b.kind = "api-key") :
    Authorization.resolve parse r (stores s err base) (.bound b) =
      if base.cancelled "api-key" then ⟨[],.failed "ABORTED"⟩ else
      ⟨[("api-key",b.reference)],release b r.headers (read s err b.reference)⟩ := by
  rw [Authorization.key_attempt _ _ _ _ kind]
  cases c : base.cancelled "api-key" <;> simp only [stores,kind,c,Bool.false_eq_true,ite_false,ite_true]
  cases result : read s err b.reference with
  | none | failed _ | rejected _ => rfl
  | ready key =>
    have hit : reply (read s err b.reference) = .grant key := by rw [result]; rfl
    obtain ⟨_,_,raw,_,_,ok,_⟩ := granted_raw _ _ _ _ hit
    simp [reply,release,(normalized_bytes _ _ ok).2]

private theorem binding_ref (parse : String → Option Authorization.Url) (dst : Authorization.Destination)
    (k : String) (conn : Option Authorization.Connection) (b : Authorization.Bound)
    (bound : Authorization.bind parse dst k conn = some (.bound b)) :
    ∃ c, conn = some c ∧ b.kind = k ∧ b.reference = c.reference := by
  cases conn with
  | none => simp [Authorization.bind] at bound
  | some c =>
    cases h : parse c.base with
    | none => simp [Authorization.bind,h] at bound
    | some base =>
      cases dst with
      | path _ => simp [Authorization.bind,h] at bound; cases bound; exact ⟨_,rfl,rfl,rfl⟩
      | absolute url =>
        cases target : parse url with
        | none => simp [Authorization.bind,h,target] at bound
        | some t =>
          cases skip : Pure.dshRefuseDestination t.origin base.origin t.username t.password <;>
            simp [Authorization.bind,h,target,skip] at bound
          cases bound
          exact ⟨_,rfl,rfl,rfl⟩

theorem authorized_key (parse : String → Option Authorization.Url) (connect : String → Option Authorization.Connection)
    (s : Sources) (error : String → Option Fault) (base : Authorization.Stores) (r : Authorization.Request)
    (grant : Authorization.Issued) (kind : grant.target.kind = "api-key")
    (sent : (Authorization.authorize parse connect r (stores s error base)).outcome = .grant grant) :
    ∃ src raw key, selected s grant.target.reference = some (src,raw) ∧ Origin s grant.target.reference src raw ∧
      key.toList.map Char.toNat = strip raw ∧ Authorization.validKey key = true ∧
      grant.headers = r.headers.eraseDups.map (fun n => (n,Pure.authKeyHeader n key)) := by
  obtain ⟨_,_,_,ok⟩ := Authorization.issued_binding _ _ _ _ _ sent
  obtain ⟨key,lookup,valid,headers⟩ := Authorization.key_header_scope _ _ _ _ kind _ ok
  obtain ⟨_,src,raw,found,origin,_,bytes⟩ := granted_raw _ _ _ _ lookup
  exact ⟨src,raw,key,found,origin,bytes,valid,headers⟩

/-- Stock search with a named credential and no literal override. On a route
    other than account the concrete fetch request binds that reference, the
    accepted origin and both header values to the same source lookup. -/
theorem search_dispatch (parse : String → Option Authorization.Url) (account : Option Authorization.Connection)
    (o : WebEgress.MessageOptions) (state : Sources) (error : String → Option Fault)
    (base : Authorization.Stores) (query : String) (early recording saved late : Bool)
    (http : WebEgress.Http) (route : o.route ≠ "account")
    (sent : (WebEgress.messages parse account o (stores state error base) query early recording saved late).sent = some http) :
    ∃ src raw key deployment target,
      selected state o.reference = some (src,raw) ∧ Origin state o.reference src raw ∧
      textUnits key = strip raw ∧ Authorization.validKey key = true ∧
      parse o.base = some deployment ∧ parse http.endpoint = some target ∧ target.origin = deployment.origin ∧
      target.username = "" ∧ target.password = "" ∧ http.redirect = "error" ∧ http.verb = "POST" ∧
      http.headers = WebRequestData.messagesHeaders [("x-api-key",Lean.toJson key),("authorization",Lean.toJson ("Bearer " ++ key))] o.version := by
  obtain ⟨g,c,dep,t,ok,connection,pbase,pt,origin,user,pw,_,redirect,verb,fields⟩ := WebEgress.messages_receiver parse account o (stores state error base) query early recording saved late http sent
  obtain ⟨ord,_,_,_⟩ := Authorization.absolute_release _ _ _ _ _ rfl _ ok
  have kg : g.target.kind = "api-key" := by
    simpa [WebEgress.messageRequest,Pure.searchBilling,Pure.authBillingOrder,route] using ord
  obtain ⟨_,_,bound,_⟩ := Authorization.issued_binding _ _ _ _ _ ok
  obtain ⟨c',con,k,ref⟩ := binding_ref _ _ _ _ _ bound
  rw [← k,kg] at con
  simp [WebEgress.messageConnection,kg] at con connection
  subst c
  subst c'
  obtain ⟨src,raw,key,sel,belongs,bytes,valid,headers⟩ := authorized_key _ _ _ _ _ _ _ kg ok
  rw [ref] at sel belongs
  refine ⟨src,raw,key,dep,t,sel,belongs,bytes,valid,pbase,pt,origin,user,pw,redirect,verb,?_⟩
  rw [fields,headers]
  rfl


/-- The lookup may reveal absence, a rejection category, or a provider failure.
    For accepted keys only their usability is public. -/
inductive ReadStatus | missing | failed (error : Fault) | rejected (reason : Reason) | usable
  deriving DecidableEq, Repr

def status : Read → ReadStatus
  | .ready _ => .usable
  | .none => .missing
  | .rejected why => .rejected why
  | .failed e => .failed e

theorem usable_iff (s : Sources) (err : String → Option Fault) (ref : String) :
    status (read s err ref) = .usable ↔ err ref = none ∧ ∃ src raw key,
      selected s ref = some (src,raw) ∧ normalize raw = .ok key := by
  cases f : err ref with
  | some e => simp [read,status,f]
  | none =>
    cases sel : selected s ref with
    | none => simp [read,status,f,sel]
    | some p =>
      obtain ⟨src,raw⟩ := p
      cases n : normalize raw <;> simp [read,status,f,sel,n]

theorem diagnostics_private (owner ref : String) (a b : Read) (same : status a = status b) :
    publicFailure owner ref a = publicFailure owner ref b := by
  cases a <;> cases b <;> simp_all [status,publicFailure]

open Authorization in
private def headerNames : Authorization.Reply Issued → Authorization.Reply Issued
  | .grant g => .grant {g with headers := g.headers.map fun p => (p.1,"")}
  | .failed e => .failed e
  | .absent => .absent

/-- Public authorization trace: ordered reads, refusal code, destination,
    bound reference, credential kind and ordered header names. -/
def authorizationView (a : Authorization.Attempt) : Authorization.Attempt :=
  {a with outcome := headerNames a.outcome}

open Authorization in
private theorem choose_view (f : Candidate → Attempt) (xs : List Candidate) :
    authorizationView (choose f xs) = choose (fun c => authorizationView (f c)) xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    cases h : f c with
    | mk rs o =>
      cases o <;> simp only [choose,h,authorizationView,headerNames]
      exact congrArg (fun a : Attempt => (⟨rs ++ a.reads,a.outcome⟩ : Attempt)) ih

open Authorization in
private theorem choose_agree (f g : Candidate → Attempt) (xs : List Candidate)
    (agree : ∀ c ∈ xs, f c = g c) : choose f xs = choose g xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    have top := agree c (by simp)
    have tail := ih (fun x hx => agree x (by simp [hx]))
    simp only [choose,top,tail]

private theorem release_view (b : Authorization.Bound) (names : List String) (a z : Read)
    (same : status a = status z) : headerNames (release b names a) = headerNames (release b names z) := by
  cases a <;> cases z <;> simp_all [status,headerNames,release,List.map_map,Function.comp_def]

open Authorization in
/-- Only the selected API-key connection's reference needs to agree in public status.
    Unrelated secrets and layer contents can vary arbitrarily on both sides. -/
theorem authorization_private (parse : String → Option Url) (connect : String → Option Connection)
    (r : Request) (base : Stores) (s t : Sources) (es et : String → Option Fault)
    (same : ∀ c, connect "api-key" = some c →
      status (read s es c.reference) = status (read t et c.reference)) :
    authorizationView (authorize parse connect r (stores s es base)) =
      authorizationView (authorize parse connect r (stores t et base)) := by
  unfold authorize
  rw [choose_view,choose_view]
  apply choose_agree
  intro candidate mem
  cases candidate with
  | unresolved k => rfl
  | bound b =>
    by_cases key : b.kind = "api-key"
    · obtain ⟨k,_,bound⟩ := List.mem_filterMap.mp mem
      obtain ⟨conn,hit,kind,ref⟩ := binding_ref _ _ _ _ _ bound
      rw [← kind,key] at hit
      rw [candidate_exact _ _ _ _ _ _ key,candidate_exact _ _ _ _ _ _ key]
      cases hc : base.cancelled "api-key" <;> simp [authorizationView,ref,release_view _ _ _ _ (same _ hit)]
    · cases result : parse b.endpoint <;> simp [Authorization.resolve,key,stores,result]
      rfl

open WebEgress in
def searchView (out : Observed) :=
  (out.journal, out.sent.map fun http => (http.endpoint,http.verb,http.redirect,http.body))

open Authorization WebEgress in
private theorem message_view (o : MessageOptions) (q : String) (a b : Authorization.Reply Issued)
    (before record ok after : Bool) (same : headerNames a = headerNames b) :
    searchView (messageOut o q a before record ok after) = searchView (messageOut o q b before record ok after) := by
  cases a <;> cases b <;> simp_all [headerNames]
  cases before <;> cases ok <;> cases after <;> simp [searchView,messageOut]

open Authorization WebEgress in
/-- From raw credential sources to the stock search journal and Fetch call.
    Includes misses, both billing routes, account fallback and no-send schedules. -/
theorem search_noninterference (parse : String → Option Url) (account : Option Connection) (o : MessageOptions)
    (base : Stores) (s t : Sources) (es et : String → Option Fault) (query : String)
    (early recording saved late : Bool)
    (same : status (read s es o.reference) = status (read t et o.reference)) :
    searchView (messages parse account o (stores s es base) query early recording saved late) =
      searchView (messages parse account o (stores t et base) query early recording saved late) := by
  have auth := authorization_private parse (messageConnection o account) (messageRequest o) base s t es et
    (fun c h => by simp [messageConnection] at h; subst c; exact same)
  apply message_view
  exact congrArg Attempt.outcome auth

open Authorization WebEgress in
/-- Replacing a well-formed referenced key by any other well-formed key,
    even from a different source, preserves both public outputs. -/
theorem raw_keys_private (parse : String → Option Url) (account : Option Connection)
    (o : MessageOptions) (base : Stores) (s t : Sources) (es et : String → Option Fault)
    (query : String) (early recording saved late : Bool)
    (left : selected s o.reference = some (srcA,rawA)) (right : selected t o.reference = some (srcB,rawB))
    (validA : normalize rawA = .ok keyA) (validB : normalize rawB = .ok keyB)
    (availableA : es o.reference = none) (availableB : et o.reference = none) :
    searchView (messages parse account o (stores s es base) query early recording saved late) =
      searchView (messages parse account o (stores t et base) query early recording saved late) := by
  apply search_noninterference
  exact ((usable_iff ..).2 ⟨availableA,_,_,_,left,validA⟩).trans
    ((usable_iff ..).2 ⟨availableB,_,_,_,right,validB⟩).symm

end HarnessSecurity.KeyAuthorization
