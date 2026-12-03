import FilesTransport
import «PiDeepSeekProgram.types»

namespace HarnessSecurity.PiDeepSeek
open Pure

/-- Lookup for a single chat model ID after filtering the dynamic catalog to chat models.
    The stock runtime inserts the baseline first and each eligible overlay afterwards. -/
def catalogField (id : String) (base : α) (entries : List (String × α)) : α :=
  entries.foldl (fun field entry => if entry.1 = id then entry.2 else field) base

theorem last_matching_catalog_entry_wins (id : String) (base field : α) (entries : List (String × α)) :
    catalogField id base (entries ++ [(id,field)]) = field := by simp [catalogField, List.foldl_append]

theorem unrelated_catalog_entry_preserves_selection (id other : String) (base field : α)
    (entries : List (String × α)) (h : other ≠ id) :
    catalogField id base (entries ++ [(other,field)]) = catalogField id base entries := by
  simp [catalogField, List.foldl_append,h]

inductive Record where
  | absent | key (value : String) | other | readError
  deriving Repr, DecidableEq

structure Grant where
  source : String
  key : String
  deriving Repr, DecidableEq

def ambient (env : String → Option String) : Option Grant := do
  let k ← env piDsEnv
  guard (!k.isEmpty)
  return ⟨piDsEnv,k⟩

def resolve (store : String → Record) (env : String → Option String) : Option Grant :=
  match store piDsProvider with
  | .key k => if k.isEmpty then ambient env else some ⟨"stored credential",k⟩
  | .absent => ambient env
  | .other | .readError => none

theorem stored_key_wins (store : String → Record) (env : String → Option String) (k : String)
    (stored : store "deepseek" = .key k) (present : k.isEmpty = false) :
    resolve store env = some ⟨"stored credential",k⟩ := by simp [resolve,piDsProvider,stored,present]

theorem incompatible_record_blocks_fallback (store : String → Record) (env : String → Option String)
    (h : store "deepseek" = .other ∨ store "deepseek" = .readError) : resolve store env = none := by
  rcases h with h|h <;> simp [resolve,piDsProvider,h]

theorem grant_from_selected_slot (s t : String → Record) (e f : String → Option String)
    (hs : s "deepseek" = t "deepseek") (he : e "DEEPSEEK_API_KEY" = f "DEEPSEEK_API_KEY") :
    resolve s e = resolve t f := by simp only [resolve,ambient,piDsProvider,piDsEnv,hs,he]

theorem ambient_exact (env : String → Option String) (g : Grant) :
    ambient env = some g ↔ ∃ k, env piDsEnv = some k ∧ k.isEmpty = false ∧ g = ⟨piDsEnv,k⟩ := by
  cases h : env piDsEnv with
  | none => simp [ambient,h]
  | some k =>
    by_cases empty : k = ""
    · simp [ambient,h,empty]
    · simp [ambient,h,empty]
      exact eq_comm

theorem selected_material (store : String → Record) (env : String → Option String) (g : Grant)
    (issued : resolve store env = some g) :
    (store "deepseek" = .key g.key ∧ g.key.isEmpty = false ∧ g.source = "stored credential") ∨
    ((store "deepseek" = .absent ∨ store "deepseek" = .key "") ∧
      env "DEEPSEEK_API_KEY" = some g.key ∧ g.key.isEmpty = false ∧ g.source = "DEEPSEEK_API_KEY") := by
  cases src : store piDsProvider with
  | other | readError => simp [resolve,src] at issued
  | absent =>
    have h : ambient env = some g := by simpa [resolve,src] using issued
    obtain ⟨k,found,nonempty,rfl⟩ := (ambient_exact ..).mp h
    exact Or.inr ⟨Or.inl src,found,nonempty,rfl⟩
  | key k =>
    cases empty : k.isEmpty with
    | false =>
      simp [resolve,src,empty] at issued
      subst g
      exact Or.inl ⟨src,empty,rfl⟩
    | true =>
      have h : ambient env = some g := by simpa [resolve,src,empty] using issued
      obtain ⟨v,found,nonempty,rfl⟩ := (ambient_exact ..).mp h
      have kEmpty : k = "" := by simpa using empty
      exact Or.inr ⟨Or.inr (kEmpty ▸ src),found,nonempty,rfl⟩

/-- Compiled list of property reads in buildParams and its options-taking
    helpers. The public transcript, model, compatibility and cache arguments
    and JSON encoder are held fixed by the same builder on the two sides. -/
def bodyArgs (options : String → α) := piDsBodyOptions.toList.map options

theorem api_key_is_private_to_body (opts : String → α) (k : α) :
    bodyArgs (fun field => if field = "apiKey" then k else opts field) = bodyArgs opts := by
  simp [bodyArgs,piDsBodyOptions]

structure Packet where
  url : String
  verb : String
  authorization : String
  contentType : String
  body : String
  deriving Repr, DecidableEq

def firstHop (model body : String) (store : String → Record) (env : String → Option String) : Option Packet := do
  guard (piDsModels.contains model)
  let g ← resolve store env
  let header ← FilesTransport.headerValue (piDsBearer g.key)
  return ⟨piDsUrl,piDsVerb,header,piDsContentType,body⟩

theorem first_hop_exact (model body : String) (store : String → Record) (env : String → Option String)
    (packet : Packet) :
    firstHop model body store env = some packet ↔
    model ∈ piDsModels.toList ∧ ∃ g h, resolve store env = some g ∧
      FilesTransport.headerValue ("Bearer " ++ g.key) = some h ∧
      packet = ⟨"https://api.deepseek.com/chat/completions","POST",h,"application/json",body⟩ := by
  by_cases hm : model ∈ piDsModels
  · cases granted : resolve store env with
    | none => simp [firstHop,hm,granted]
    | some g =>
      cases hdr : FilesTransport.headerValue ("Bearer " ++ g.key) <;>
        simp [firstHop,hm,granted,piDsBearer,hdr,piDsUrl,piDsVerb,piDsContentType]
      exact eq_comm
  · simp [firstHop,hm]

structure Failure where
  providerError : Bool
  status : Option Int
  hint : String
  proceed : Bool

/-- proceed records a live signal and successful callback/backoff. A list
    enumerates consecutive failures before a success, if retries reach it. -/
def retriable (f : Failure) : Bool :=
  f.providerError && f.proceed && piDsRetry f.hint f.status.isSome (f.status.getD 0)

def sends (p : Packet) : Nat → List Failure → List Packet
  | n+1, f::fs => p :: (if retriable f then sends p n fs else [])
  | _, _ => [p]

def dispatch (model body : String) (store : String → Record) (env : String → Option String)
    (budget : Nat) (errors : List Failure) :=
  (firstHop model body store env).toList.flatMap (fun p => sends p budget errors)

theorem each_attempt_same (p q : Packet) (budget : Nat) (errors : List Failure)
    (h : q ∈ sends p budget errors) : q = p := by
  induction budget generalizing errors with
  | zero => simpa [sends] using h
  | succ n ih =>
    cases errors with
    | nil => simpa [sends] using h
    | cons f fs =>
      simp only [sends,List.mem_cons] at h
      rcases h with eq|rest
      · exact eq
      · split at rest
        · exact ih _ rest
        · contradiction

theorem retry_limit (p : Packet) (budget : Nat) (errors : List Failure) :
    (sends p budget errors).length ≤ budget+1 := by
  induction budget generalizing errors with
  | zero => simp [sends]
  | succ n ih =>
    cases errors with
    | nil => simp [sends]
    | cons f fs =>
      by_cases h : retriable f <;> simp [sends,h]
      exact ih fs

theorem every_dispatch_uses_selected_grant (model body : String) (store : String → Record)
    (env : String → Option String) (budget : Nat) (errors : List Failure) (packet : Packet)
    (sent : packet ∈ dispatch model body store env budget errors) :
    ∃ g h, resolve store env = some g ∧ FilesTransport.headerValue ("Bearer " ++ g.key) = some h ∧
      packet = ⟨"https://api.deepseek.com/chat/completions","POST",h,"application/json",body⟩ := by
  obtain ⟨p,h,mem⟩ := List.mem_flatMap.mp sent
  have eq := each_attempt_same _ _ _ _ mem
  subst packet
  exact ((first_hop_exact ..).mp (by simpa using h)).2

/-- Snapshot of an entry used by the stock offline catalog's provider and chat filters.
    Producers normalize a legacy entry without an operation type to chat. -/
structure CatalogEntry where
  provider : String
  chat : Bool
  id : String
  baseUrl : String

def restoredBase (model : String) (localStamp cacheStamp : Option Int) (entries : List CatalogEntry) : String :=
  if piDsCatalogIsNewer localStamp.isSome (localStamp.getD 0) cacheStamp.isSome (cacheStamp.getD 0) then
    catalogField model piDsBase ((entries.filter (fun e => e.provider == piDsProvider && e.chat)).map
      (fun e => (e.id,e.baseUrl)))
  else piDsBase

/-- Physical DeepSeek API-key chat, default headers and options, after a successful offline restore.
    sdkUrl is the SDK URL constructor for the selected base and fixed chat resource. -/
def catalogDispatch (sdkUrl : String → Option String) (model body : String) (localStamp cacheStamp : Option Int)
    (entries : List CatalogEntry) (store : String → Record) (env : String → Option String)
    (budget : Nat) (errors : List Failure) : List Packet := Id.run do
  let some url := sdkUrl (restoredBase model localStamp cacheStamp entries) | return []
  return (dispatch model body store env budget errors).map (fun p => {p with url})

theorem catalog_send_uses_selected_base (sdkUrl : String → Option String) (model body : String)
    (localStamp cacheStamp : Option Int) (entries : List CatalogEntry)
    (store : String → Record) (env : String → Option String) (budget : Nat) (errors : List Failure) (p : Packet)
    (sent : p ∈ catalogDispatch sdkUrl model body localStamp cacheStamp entries store env budget errors) :
    sdkUrl (restoredBase model localStamp cacheStamp entries) = some p.url ∧
      ∃ g, resolve store env = some g ∧ FilesTransport.headerValue ("Bearer " ++ g.key) = some p.authorization := by
  cases url : sdkUrl (restoredBase model localStamp cacheStamp entries) with
  | none => simp [catalogDispatch,url] at sent
  | some addr =>
    obtain ⟨q,h,rfl⟩ : ∃ q ∈ dispatch model body store env budget errors, {q with url := addr} = p := by
      simpa [catalogDispatch,url] using sent
    obtain ⟨g,hdr,granted,value,rfl⟩ := every_dispatch_uses_selected_grant _ _ _ _ _ _ _ h
    exact ⟨rfl,g,granted,value⟩

theorem stale_cache_preserves_stock_base (model : String) (builtin stamp : Int) (entries : List CatalogEntry)
    (older : stamp ≤ builtin) : restoredBase model (some builtin) (some stamp) entries = piDsBase := by
  simp [restoredBase,piDsCatalogIsNewer,Int.not_lt.mpr older]

theorem stale_cache_sends_to_builtin_api (sdkUrl : String → Option String) (model body : String)
    (builtin stamp : Int) (entries : List CatalogEntry) (store : String → Record) (env : String → Option String)
    (budget : Nat) (errors : List Failure) (p : Packet) (older : stamp ≤ builtin)
    (stock : sdkUrl piDsBase = some piDsUrl)
    (sent : p ∈ catalogDispatch sdkUrl model body (some builtin) (some stamp) entries store env budget errors) :
    p.url = "https://api.deepseek.com/chat/completions" := by
  have h := (catalog_send_uses_selected_base _ _ _ _ _ _ _ _ _ _ _ sent).1
  rw [stale_cache_preserves_stock_base _ _ _ _ older,stock] at h
  exact (Option.some.inj h).symm

def publicWire (p : Packet) := (p.url,p.verb,p.contentType,p.body)

theorem sends_public_equal (p q : Packet) (h : publicWire p = publicWire q) (n : Nat) (fs : List Failure) :
    (sends p n fs).map publicWire = (sends q n fs).map publicWire := by
  induction n generalizing fs with
  | zero => simp [sends,h]
  | succ n ih =>
    cases fs with
    | nil => simp [sends,h]
    | cons f rest => by_cases b : retriable f <;> simp [sends,b,h,ih]

theorem credential_substitution_preserves_wire (model : String) (opts : String → α)
    (body : List α → String) (k l : α) (s t : String → Record) (e f : String → Option String)
    (p q : Packet) (n : Nat) (failures : List Failure)
    (hp : firstHop model (body (bodyArgs (fun a => if a = "apiKey" then k else opts a))) s e = some p)
    (hq : firstHop model (body (bodyArgs (fun a => if a = "apiKey" then l else opts a))) t f = some q) :
    (sends p n failures).map publicWire = (sends q n failures).map publicWire := by
  rw [api_key_is_private_to_body] at hp hq
  obtain ⟨_,_,_,_,_,ep⟩ := (first_hop_exact ..).mp hp
  obtain ⟨_,_,_,_,_,eq⟩ := (first_hop_exact ..).mp hq
  exact sends_public_equal _ _ (by simp [ep,eq,publicWire]) _ _

end HarnessSecurity.PiDeepSeek
