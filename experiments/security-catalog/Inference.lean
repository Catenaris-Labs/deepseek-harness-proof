import ModelListing
import «InferenceProgram.types»

namespace HarnessSecurity.Inference
open Authorization ModelListing Pure Lean

/-- Values supplied by the serializer, extension preparation and public request identity. -/
structure Fields where
  payload : String
  user : String
  session : Option String
  compact : Bool
  betas : List String

structure Send where
  url : String
  verb : String
  redirect : String
  headers : Json
  body : String
  deriving BEq

def applicationHeaders (credentials : Authorization.Headers) (fields : Fields) : Json :=
  let before := [(catalogAgentKey,catalogAgent),("content-type",inferenceContent),("accept",inferenceAccept)]
  let version := [("anthropic-version",inferenceVersion)]
  let beta := if fields.betas.isEmpty then [] else [("anthropic-beta",String.intercalate "," fields.betas)]
  let session := fields.session.toList.map (fun s => ("x-deepseek-harness-session-id",s))
  let compact := if fields.compact then [("x-deepseek-harness-compact","1")] else []
  Json.mkObj ((before ++ credentials ++ version ++ beta ++ [("x-deepseek-harness-user-id",fields.user)] ++
    session ++ compact).map (fun (n,v) => (n,toJson v)))

def packet (credentials : Authorization.Headers) (fields : Fields) : Send :=
  ⟨inferenceUrl,inferenceVerb,inferenceRedirect,applicationHeaders credentials fields,fields.payload⟩

/-- Each input is an observed attempt boundary. A pre-send exception/cancellation
ends this request. A file-resolution fallback continues without a Messages send.
After fetch, only the Files retry branch can start another attempt. Finite lists
also represent prefixes of an unfinished request. -/
inductive Step
  | stop
  | inlineFallback
  | fetch (fields : Fields) (retry : Bool)

def attemptTrace (credentials : Authorization.Headers) (canRetry : Bool) : List Step → List Send
  | [] => []
  | .stop :: _ => []
  | .inlineFallback :: rest => attemptTrace credentials canRetry rest
  | .fetch f stale :: rest => packet credentials f ::
      (if stale && canRetry then attemptTrace credentials false rest else [])

abbrev attempts (credentials : Authorization.Headers) := attemptTrace credentials true

def execute (reply : Authorization.Reply Issued) (steps : List Step) : List Send :=
  match reply with
  | .grant grant => attempts grant.headers steps
  | _ => []

def stockGrant (route : Route) (parse : String → Option Url) (reference : String) (s : Stores) :=
  grantAt route inferenceBase parse ⟨inferenceBase,reference⟩ s

private theorem member_packet (headers : Authorization.Headers) (canRetry : Bool) (steps : List Step) (send : Send)
    (seen : send ∈ attemptTrace headers canRetry steps) : ∃ f retry, Step.fetch f retry ∈ steps ∧ send = packet headers f := by
  induction steps generalizing canRetry with
  | nil => simp [attemptTrace] at seen
  | cons x xs ih =>
    cases x with
    | stop => simp [attemptTrace] at seen
    | inlineFallback =>
      obtain ⟨f,b,m,e⟩ := ih canRetry seen
      exact ⟨f,b,List.mem_cons_of_mem _ m,e⟩
    | fetch f b =>
      simp only [attemptTrace,List.mem_cons] at seen
      rcases seen with eq | tail
      · exact ⟨f,b,List.mem_cons_self,eq⟩
      · split at tail
        · obtain ⟨g,c,m,e⟩ := ih false tail
          exact ⟨g,c,List.mem_cons_of_mem _ m,e⟩
        · contradiction

private theorem attempt_bound (headers : Authorization.Headers) (steps : List Step) (canRetry : Bool) :
    (attemptTrace headers canRetry steps).length ≤ (if canRetry then 2 else 1) := by
  induction steps generalizing canRetry with
  | nil => cases canRetry <;> simp [attemptTrace]
  | cons x xs ih =>
    cases x with
    | stop => cases canRetry <;> simp [attemptTrace]
    | inlineFallback => exact ih canRetry
    | fetch f stale =>
      have rest := ih false
      cases canRetry <;> cases stale <;> simp_all [attemptTrace]

theorem at_most_two_posts (reply : Authorization.Reply Issued) (steps : List Step) :
    (execute reply steps).length ≤ 2 := by
  cases reply with
  | absent | failed _ => simp [execute]
  | grant g => exact attempt_bound g.headers steps true

theorem trace_has_grant (route : Route) (parse : String → Option Url) (reference : String) (s : Stores)
    (steps : List Step) (send : Send) (seen : send ∈ execute (stockGrant route parse reference s).outcome steps) :
    ∃ g f retry, (stockGrant route parse reference s).outcome = .grant g ∧ Step.fetch f retry ∈ steps ∧
      g.target.kind = kind route ∧ g.target.endpoint = "https://api.deepseek.com/anthropic" ∧
      send = packet g.headers f ∧ send.url = "https://api.deepseek.com/anthropic/v1/messages" ∧
      send.verb = "POST" ∧ send.redirect = "error" := by
  cases h : (stockGrant route parse reference s).outcome with
  | absent => simp [h,execute] at seen
  | failed _ => simp [h,execute] at seen
  | grant g =>
    obtain ⟨f,b,m,rfl⟩ := member_packet _ true _ _ (by simpa [h,execute] using seen)
    obtain ⟨_,allowed,ep,_⟩ := absolute_release parse (fun _ => some (⟨inferenceBase,reference⟩ : Connection))
      (requestAt route inferenceBase) s inferenceBase rfl g h
    have tag : g.target.kind = kind route := by
      cases route <;> simpa [requestAt,kind,catalogKeyAccepts,catalogAccountAccepts,catalogKeyKind,catalogAccountKind] using allowed
    exact ⟨g,f,b,rfl,m,tag,ep,rfl,rfl,rfl,rfl⟩

theorem key_sends (parse : String → Option Url) (reference : String) (s : Stores) (steps : List Step)
    (send : Send) (seen : send ∈ execute (stockGrant .key parse reference s).outcome steps) :
    ∃ key f, s.key reference = .grant key ∧ validKey key = true ∧ send = packet [("x-api-key",key)] f := by
  obtain ⟨g,f,_,hit,_,_,_,eq,_⟩ := trace_has_grant _ _ _ _ _ _ seen
  obtain ⟨key,read,valid,headers⟩ := key_header_from_storeAt parse inferenceBase ⟨inferenceBase,reference⟩ s g hit
  exact ⟨key,f,read,valid,headers ▸ eq⟩

theorem account_sends (parse : String → Option Url) (reference : String) (s : Stores) (steps : List Step)
    (send : Send) (seen : send ∈ execute (stockGrant .account parse reference s).outcome steps) :
    ∃ token f, s.account.record = .grant token ∧
      authIssuerDenied s.account.inference token.issuer.hostname token.issuer.origin s.account.platform = false ∧
      send = packet [("x-dsh-auth-token",token.token)] f := by
  obtain ⟨g,f,_,hit,_,_,_,eq,_⟩ := trace_has_grant _ _ _ _ _ _ seen
  obtain ⟨t,_,read,_,_,_,_,_,issuer,headers⟩ := account_header_from_storeAt parse inferenceBase ⟨inferenceBase,reference⟩ s g hit
  exact ⟨t,f,read,issuer,headers ▸ eq⟩

theorem missing_grant_no_send (reply : Authorization.Reply Issued) (steps : List Step)
    (missing : ∀ g, reply ≠ .grant g) : execute reply steps = [] := by
  cases reply <;> simp_all [execute]

theorem stopped_attempt_no_send (headers : Authorization.Headers) (later : List Step) :
    attempts headers (.stop :: later) = [] := rfl

end HarnessSecurity.Inference
