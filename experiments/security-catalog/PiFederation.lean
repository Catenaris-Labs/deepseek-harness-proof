import PiOAuthTransport
import PiJSONWire
import JsText
import «PiFederationProgram.types»

namespace HarnessSecurity.PiFederation
open PiRedirect

/-- The Bun lookup is the observed fallback after its own platform guard. -/
structure Environment where
  requestEnv : String → Option String
  process : String → Option String
  bun : String → Option String

def nonempty (s : Option String) := s.filter (fun v => v != "")
def field (e : Environment) (name : String) :=
  (nonempty (e.requestEnv name)).orElse (fun _ =>
    (nonempty (e.process name)).orElse (fun _ => nonempty (e.bun name)))

/-- Header names are the results of JavaScript case folding on own entries.
    An absent value represents a null header. Whitespace-only API keys and
    whitespace-only header values have different eligibility semantics. -/
def requestAuth (key : Option String) (headers : List (String × Option String)) : Bool :=
  (key.getD "") != "" || headers.any fun (name,value) =>
    Pure.afAuthHeader name && JsText.trim (value.getD "") != ""

theorem request_auth_iff (key : Option String) (headers : List (String × Option String)) :
    requestAuth key headers = true ↔ key.getD "" ≠ "" ∨
      ∃ row ∈ headers, (row.1 = "authorization" ∨ row.1 = "x-api-key" ∨ row.1 = "cf-aig-authorization") ∧
        JsText.trim (row.2.getD "") ≠ "" := by
  simp [requestAuth,Pure.afAuthHeader,List.any_eq_true]

structure Config where
  rule : String
  org : String
  file : String
  account : Option String
  workspace : Option String
  deriving Repr, DecidableEq

/-- hasAuth is the provider's hasRequestAuth result on the prepared options. -/
def selected (provider : String) (hasAuth : Bool) (e : Environment) : Option Config := do
  guard (!Pure.afBlocked provider hasAuth)
  let rule := field e Pure.afRule
  let org := field e Pure.afOrg
  let file := field e Pure.afFile
  guard (!Pure.afIncomplete rule.isSome org.isSome file.isSome)
  return ⟨rule.getD "",org.getD "",file.getD "",field e Pure.afAccount,field e Pure.afWorkspace⟩

theorem selected_iff (provider : String) (auth : Bool) (e : Environment) (c : Config) :
    selected provider auth e = some c ↔
    provider = "anthropic" ∧ auth = false ∧ field e Pure.afRule = some c.rule ∧
    field e Pure.afOrg = some c.org ∧ field e Pure.afFile = some c.file ∧
    field e Pure.afAccount = c.account ∧ field e Pure.afWorkspace = c.workspace := by
  cases c
  by_cases same : provider = "anthropic" <;> cases auth <;>
    cases r : field e Pure.afRule <;> cases o : field e Pure.afOrg <;> cases f : field e Pure.afFile <;>
    simp [selected,Pure.afBlocked,Pure.afIncomplete,same,r,o,f]

def utf16Length (s : String) : Nat :=
  (s.toList.map (fun c => if c.toNat ≤ 65535 then 1 else 2)).sum

def acceptable (assertion : String) : Bool :=
  assertion != "" && !Pure.afOversize (utf16Length assertion)

structure Exchange where
  config : Config
  assertion : String
  deriving Repr, DecidableEq

/-- A fresh credential-provider invocation at the stock HTTPS endpoint.
    read returns Node's decoded UTF-8 file content or none on failure. -/
def prepare (provider : String) (auth : Bool) (e : Environment) (read : String → Option String) :
    Option Exchange := do
  let config ← selected provider auth e
  let text ← read config.file
  let assertion := JsText.trim text
  guard (acceptable assertion)
  return ⟨config,assertion⟩

theorem assertion_origin_iff (provider : String) (auth : Bool) (e : Environment)
    (read : String → Option String) (x : Exchange) :
    prepare provider auth e read = some x ↔
    selected provider auth e = some x.config ∧ ∃ raw, read x.config.file = some raw ∧
      x.assertion = JsText.trim raw ∧ x.assertion ≠ "" ∧ utf16Length x.assertion ≤ 16384 := by
  cases c : selected provider auth e with
  | none => simp [prepare,c]
  | some cfg =>
    cases h : read cfg.file with
    | none =>
      constructor
      · simp [prepare,c,h]
      · rintro ⟨eq,raw,hr,_⟩
        cases Option.some.inj eq
        simp_all
    | some raw =>
      cases x with
      | mk config assertion =>
        simp [prepare,c,h,acceptable,Pure.afOversize,guard,Option.bind_eq_some_iff]
        constructor
        · rintro ⟨⟨nonblank,small⟩,rfl,rfl⟩
          exact ⟨rfl,raw,h,rfl,nonblank,by omega⟩
        · rintro ⟨rfl,other,found,rfl,nonblank,small⟩
          have eq := Option.some.inj (h.symm.trans found)
          subst other
          exact ⟨⟨nonblank,by omega⟩,rfl,rfl⟩

def payload (x : Exchange) : String :=
  let c := x.config
  let pairs := [("grant_type",Pure.afGrant),("assertion",x.assertion),
                ("federation_rule_id",c.rule),("organization_id",c.org)] ++
    c.account.toList.map (fun v => ("service_account_id",v)) ++
    c.workspace.toList.map (fun v => ("workspace_id",v))
  "{" ++ String.intercalate "," (pairs.map fun (k,v) => PiJSONWire.quote k ++ ":" ++ PiJSONWire.quote v) ++ "}"

def endpoint : Target := ⟨⟨Pure.afScheme,Pure.afHostname,Pure.afPort⟩,Pure.afEndpoint⟩

def initial (x : Exchange) : Hop := ⟨endpoint,Pure.afMethod,none,some (payload x)⟩

/-- Exact recipients and bytes of the identity assertion under the modeled
    Fetch redirect rules. Includes only hops that still carry the body. -/
theorem assertion_recipients (x : Exchange) (rs : List PiRedirect.Reply) :
    PiOAuthTransport.formSends (hops (initial x) Pure.piRedirectLimit.toNat rs) =
      (PiOAuthTransport.destinations endpoint Pure.piRedirectLimit.toNat rs).map
        (fun dst => (dst,payload x)) :=
  PiOAuthTransport.post_form_destinations _ _ _ _ rfl rfl

/-- Actual assertion-bearing dispatches of a fresh exchange, including
    preparation failure and omitted bodies after an admitted redirect. -/
def sends (provider : String) (auth : Bool) (e : Environment) (read : String → Option String)
    (rs : List PiRedirect.Reply) : List (Target × String) :=
  (prepare provider auth e read).toList.flatMap fun x =>
    PiOAuthTransport.formSends (hops (initial x) Pure.piRedirectLimit.toNat rs)

private theorem prepared_send_iff (provider : String) (auth : Bool) (e : Environment) (read : String → Option String)
    (rs : List PiRedirect.Reply) (dst : Target) (bytes : String) :
    (dst,bytes) ∈ sends provider auth e read rs ↔
    ∃ c raw, selected provider auth e = some c ∧ read c.file = some raw ∧
      JsText.trim raw ≠ "" ∧ utf16Length (JsText.trim raw) ≤ 16384 ∧
      dst ∈ PiOAuthTransport.destinations endpoint Pure.piRedirectLimit.toNat rs ∧
      bytes = payload ⟨c,JsText.trim raw⟩ := by
  constructor
  · intro seen
    obtain ⟨x,issued,packet⟩ := List.mem_flatMap.mp seen
    obtain ⟨sel,raw,hr,eq,nonblank,small⟩ := (assertion_origin_iff ..).mp (Option.mem_toList.mp issued)
    rw [assertion_recipients] at packet
    obtain ⟨_,hd,hp⟩ := List.mem_map.mp packet
    cases hp
    cases x; cases eq
    exact ⟨_,raw,sel,hr,nonblank,small,hd,rfl⟩
  · rintro ⟨c,raw,sel,hr,hv,small,hd,rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨⟨c,JsText.trim raw⟩,Option.mem_toList.mpr ((assertion_origin_iff ..).mpr
      ⟨sel,raw,hr,rfl,hv,small⟩),?_⟩
    rw [assertion_recipients]
    exact List.mem_map.mpr ⟨dst,hd,rfl⟩

/-- From prepared request credentials and the named environment fields all the
    way to a dispatch carrying the serialized assertion. -/
theorem send_iff (provider : String) (key : Option String) (headers : List (String × Option String))
    (e : Environment) (read : String → Option String) (rs : List PiRedirect.Reply) (dst : Target)
    (bytes : String) :
    (dst,bytes) ∈ sends provider (requestAuth key headers) e read rs ↔
      ∃ (c : Config) (raw : String), (provider = "anthropic" ∧ requestAuth key headers = false ∧
        field e Pure.afRule = some c.rule ∧ field e Pure.afOrg = some c.org ∧
        field e Pure.afFile = some c.file ∧ field e Pure.afAccount = c.account ∧
        field e Pure.afWorkspace = c.workspace) ∧ read c.file = some raw ∧
        JsText.trim raw ≠ "" ∧ utf16Length (JsText.trim raw) ≤ 16384 ∧
        dst ∈ PiOAuthTransport.destinations endpoint Pure.piRedirectLimit.toNat rs ∧
        bytes = payload ⟨c,JsText.trim raw⟩ := by
  simp only [prepared_send_iff,selected_iff]

private theorem visible_trace (allow : Target → Bool) (x : Exchange) (rs : List PiRedirect.Reply)
    (policy : ∀ d ∈ PiOAuthTransport.destinations endpoint Pure.piRedirectLimit.toNat rs, allow d = true) :
    (hops (initial x) Pure.piRedirectLimit.toNat rs).map (PiOAuthTransport.observe allow) =
      hops (PiOAuthTransport.hideForm (initial x)) Pure.piRedirectLimit.toNat rs := by
  rw [← PiOAuthTransport.hide_trace]
  apply List.map_congr_left
  intro h mem
  cases dest : allow h.target with
  | true => simp [PiOAuthTransport.observe,dest]
  | false =>
    cases body : h.body with
    | none => simp [PiOAuthTransport.observe,dest,PiOAuthTransport.hideForm,← body]
    | some b =>
      have hit : (h.target,b) ∈ PiOAuthTransport.formSends (hops (initial x) Pure.piRedirectLimit.toNat rs) :=
        List.mem_filterMap.mpr ⟨h,mem,by simp [body]⟩
      rw [assertion_recipients] at hit
      obtain ⟨dst,hd,hp⟩ := List.mem_map.mp hit
      have same := congrArg Prod.fst hp
      change dst = h.target at same
      have yes := policy h.target (same ▸ hd)
      simp [dest] at yes

/-- Substitution between any two issued exchanges preserves the complete
    modeled observations at all unauthorized recipients, with only the
    approved recipients' request bodies hidden. -/
theorem private_assertion (allow : Target → Bool) (a b : Exchange) (rs : List PiRedirect.Reply)
    (policy : ∀ d ∈ PiOAuthTransport.destinations endpoint Pure.piRedirectLimit.toNat rs, allow d = true) :
    (hops (initial a) Pure.piRedirectLimit.toNat rs).map (PiOAuthTransport.observe allow) =
      (hops (initial b) Pure.piRedirectLimit.toNat rs).map (PiOAuthTransport.observe allow) := by
  rw [visible_trace allow a rs policy,visible_trace allow b rs policy]
  rfl

/-- Authorization entries from subsequent SDK header objects in merge order.
    Input names are case-folded. Other headers must be valid for a dispatch
    to be observable. Outer none denotes a rejected Authorization value. -/
def mergeAuthorization (current : Option String) : List (String × Option String) → Option (Option String)
  | [] => some current
  | (name,value)::rest => do
      if name != "authorization" then mergeAuthorization current rest else
        match value with
        | none => mergeAuthorization none rest
        | some raw => mergeAuthorization (some (← FilesTransport.headerValue raw)) rest

def messageAuthorization (minted : String) (later : List (String × Option String)) : Option (Option String) := do
  let bearer ← FilesTransport.headerValue ("Bearer " ++ minted)
  mergeAuthorization (some bearer) later

theorem stock_message_bearer (token : String) (later : List (String × Option String))
    (noAuth : ∀ row ∈ later, row.1 ≠ "authorization") :
    messageAuthorization token later = (FilesTransport.headerValue ("Bearer " ++ token)).map some := by
  have preserve (value : Option String) : mergeAuthorization value later = some value := by
    induction later with
    | nil => rfl
    | cons row rest ih =>
      obtain ⟨name,hv⟩ := row
      have skip := noAuth (name,hv) (by simp)
      simp only at skip
      simpa [mergeAuthorization,skip] using ih (fun x hx => noAuth x (List.mem_cons_of_mem _ hx))
  cases h : FilesTransport.headerValue ("Bearer " ++ token) <;> simp [messageAuthorization,h,preserve]

theorem final_auth_override (current : Option String) (raw : Option String) :
    mergeAuthorization current [("authorization",raw)] =
      (match raw with | none => some none | some s => (FilesTransport.headerValue s).map some) := by
  cases raw with
  | none => rfl
  | some s => cases h : FilesTransport.headerValue s <;> simp [mergeAuthorization,h]

theorem unrelated_files_private (provider : String) (auth : Bool) (e : Environment)
    (left right : String → Option String)
    (agree : ∀ c, selected provider auth e = some c → left c.file = right c.file) :
    prepare provider auth e left = prepare provider auth e right := by
  cases cfg : selected provider auth e with
  | none => simp [prepare,cfg]
  | some c => simp [prepare,cfg,agree c cfg]

end HarnessSecurity.PiFederation
