import PiRotation
import «PiResponsesProgram.types»

namespace HarnessSecurity.PiResponses
open PiOAuth PiRotation PiDeepSeek PiRedirect Pure

structure Route where
  provider : String
  base : String
  /-- SDK URL resolution followed by WHATWG parsing, before transport. -/
  destination : Target
  url : String

def stock : Route := ⟨"openai",responseBase,
  ⟨⟨responseScheme,responseHost,responsePort⟩,responseResource⟩,responseUrl⟩

def signedIn (r : Route) (key : String) :=
  responseClass r.provider r.base true (key.startsWith responseKeyPrefix)

def publicArgs (options : String → α) := responseBodyReads.toList.map options

theorem key_outside_public_args (opts : String → α) (replacement : α) :
    publicArgs (fun name => if name = "apiKey" ∨ name = "headers" then replacement else opts name) =
      publicArgs opts := by simp [publicArgs,responseBodyReads]

/-- The public serializer is the body builder with its two isChatGPTSignIn
    calls replaced by the same boolean. Public context includes the transcript,
    selected model, options and the results of public helper functions. -/
def packet (r : Route) (serialize : Bool → String) (key : String) : Option Packet := do
  guard (!key.isEmpty)
  let header ← FilesTransport.headerValue (piDsBearer key)
  return ⟨r.url,piDsVerb,header,piDsContentType,serialize (signedIn r key)⟩

def first (r : Route) (body : Bool → String) (won : Bool) (c : Call) (locked : Option Stored) :=
  (access won c locked).bind (packet r body)

def attempts (r : Route) (body : Bool → String) (won : Bool) (c : Call) (locked : Option Stored)
    (budget : Nat) (errors : List Failure) :=
  (first r body won c locked).toList.flatMap (fun p => sends p budget errors)

theorem packet_iff (r : Route) (body : Bool → String) (key : String) (p : Packet) :
    packet r body key = some p ↔ key.isEmpty = false ∧ ∃ h,
      FilesTransport.headerValue ("Bearer " ++ key) = some h ∧
      p = ⟨r.url,"POST",h,"application/json",body (signedIn r key)⟩ := by
  cases e : key.isEmpty <;> cases v : FilesTransport.headerValue ("Bearer " ++ key) <;>
    simp [packet,guard,e,piDsBearer,piDsVerb,piDsContentType,v,eq_comm]

theorem attempt_iff (r : Route) (body : Bool → String) (won : Bool) (c : Call) (locked : Option Stored)
    (budget : Nat) (errors : List Failure) (p : Packet) :
    p ∈ attempts r body won c locked budget errors ↔ ∃ key,
      access won c locked = some key ∧ packet r body key = some p := by
  cases k : access won c locked with
  | none => simp [attempts,first,k]
  | some key =>
    cases pk : packet r body key with
    | none => simp [attempts,first,k,pk]
    | some q =>
      simp [attempts,first,k,pk]
      constructor
      · intro m; exact (each_attempt_same q p budget errors m).symm
      · rintro rfl; cases budget <;> cases errors <;> simp [sends]

def start (r : Route) (p : Packet) : Hop := ⟨r.destination,p.verb,some p.authorization,some p.body⟩

theorem bearer_origin (r : Route) (p : Packet) (rs : List PiRedirect.Reply) (hop : Hop)
    (member : hop ∈ hops (start r p) piRedirectLimit.toNat rs) (v : String) (has : hop.auth = some v) :
    hop.target.origin = r.destination.origin ∧ v = p.authorization := by
  have bound : within r.destination.origin p.authorization (start r p) := by simp [within,start]
  exact all_hops_bound _ _ _ _ _ bound hop member v has

/-- A credential-bearing hop of any adapter retry, from the default provider
    route, has the issuer's API origin and the access token returned by the
    optimistic read or the locked reread, including a successfully saved refresh. -/
theorem stock_wire_authority (body : Bool → String) (won : Bool) (c : Call) (locked : Option Stored)
    (budget : Nat) (errors : List Failure) (p : Packet) (sent : p ∈ attempts stock body won c locked budget errors)
    (rs : List PiRedirect.Reply) (hop : Hop) (onWire : hop ∈ hops (start stock p) piRedirectLimit.toNat rs)
    (v : String) (has : hop.auth = some v) :
    p.url = "https://api.openai.com/v1/responses" ∧ hop.target.origin = ⟨"https:","api.openai.com",""⟩ ∧
    won = false ∧ ∃ key, FilesTransport.headerValue ("Bearer " ++ key) = some v ∧
      ((wantsLock c = false ∧ c.seen.access = key) ∨
       (canStart c = true ∧ c.beforeWriteOK = true ∧ c.afterWriteOK = true ∧ ∃ s, locked = some s ∧
         ((needs c.use c.lockedAt s = false ∧ postReject c.use c.postAt s = false ∧ s.access = key) ∨
          (needs c.use c.lockedAt s = true ∧ c.writeOK = true ∧ ∃ g, newGrant c locked = some g ∧
            postReject c.use c.postAt (memory g) = false ∧ g.access = key)))) := by
  obtain ⟨key,got,made⟩ := (attempt_iff ..).mp sent
  obtain ⟨_,header,h,rfl⟩ := (packet_iff ..).mp made
  obtain ⟨origin,rfl⟩ := bearer_origin _ _ _ _ onWire _ has
  obtain ⟨live,source⟩ := (delivered_source ..).mp got
  exact ⟨rfl,origin,live,key,h,source⟩

theorem stock_class (key : String) : signedIn stock key = !key.startsWith "sk-" := by
  simp [signedIn,stock,responseClass,responseBase,responseKeyPrefix]
  rfl

theorem body_substitution (r : Route) (body : Bool → String) (a b : String) (p q : Packet)
    (firstA : packet r body a = some p) (firstB : packet r body b = some q)
    (same : signedIn r a = signedIn r b) (rs : List PiRedirect.Reply) :
    (hops (start r p) piRedirectLimit.toNat rs).map eraseAuth =
      (hops (start r q) piRedirectLimit.toNat rs).map eraseAuth := by
  obtain ⟨_,_,_,rfl⟩ := (packet_iff ..).mp firstA
  obtain ⟨_,_,_,rfl⟩ := (packet_iff ..).mp firstB
  rw [redirected_public_trace, redirected_public_trace]
  simp [eraseAuth,start,same]

theorem all_retries_public (r : Route) (body : Bool → String)
    (a b : Call) (la lb : Option Stored) (ka kb : String)
    (ga : access false a la = some ka) (gb : access false b lb = some kb)
    (pa pb : Packet) (sa : packet r body ka = some pa) (sb : packet r body kb = some pb)
    (same : signedIn r ka = signedIn r kb) (budget : Nat) (errors : List Failure) (rs : List PiRedirect.Reply) :
    let view := fun p => (hops (start r p) piRedirectLimit.toNat rs).map eraseAuth
    (attempts r body false a la budget errors).map view =
      (attempts r body false b lb budget errors).map view := by
  dsimp only
  simp only [attempts,first,ga,gb,Option.bind_some,sa,sb,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have eq := body_substitution r body ka kb pa pb sa sb same rs
  induction budget generalizing errors with
  | zero => simp [sends,eq]
  | succ n ih =>
    cases errors with
    | nil => simp [sends,eq]
    | cons f fs =>
      cases h : retriable f <;> simp [sends,h,eq,ih]

/-- Replacing the options that carry the secret leaves the extracted public
    argument list and the complete retry observation invariant within a class. -/
theorem stock_public_options (opts : String → α) (replacement : α)
    (encode : List α → Bool → String) (a b : Call) (la lb : Option Stored) (ka kb : String)
    (ga : access false a la = some ka) (gb : access false b lb = some kb)
    (pa pb : Packet) (sa : packet stock (encode (publicArgs opts)) ka = some pa)
    (sb : packet stock (encode (publicArgs opts)) kb = some pb)
    (same : ka.startsWith "sk-" = kb.startsWith "sk-")
    (budget : Nat) (errors : List Failure) (rs : List PiRedirect.Reply) :
    let updated := fun name => if name = "apiKey" ∨ name = "headers" then replacement else opts name
    let view := fun p => (hops (start stock p) piRedirectLimit.toNat rs).map eraseAuth
    (attempts stock (encode (publicArgs opts)) false a la budget errors).map view =
      (attempts stock (encode (publicArgs updated)) false b lb budget errors).map view := by
  dsimp only
  rw [key_outside_public_args]
  apply all_retries_public stock _ a b la lb ka kb ga gb pa pb sa sb _ budget errors rs
  simp [stock_class,same]

end HarnessSecurity.PiResponses
