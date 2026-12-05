import PiBuiltinHooks
import JsText
import «PiAuthHeaderProgram.types»

namespace HarnessSecurity.PiAuthHeaders
open PiBuiltinHooks PiResponses PiRedirect Pure

/-- ProviderHeaders is an ordinary enumerable Record<string,string|null>. Row
    order is Object.entries order. A null value explicitly clears a header. -/
abbrev Rows := List (String × Option String)
abbrev Setting := Option (Option String)

def sameName (a b : String) := a.toLower == b.toLower

/-- ModelRuntime deletes every spelling of the overridden name, then appends. -/
def merge (base later : Rows) : Rows :=
  later.foldl (fun acc row => acc.filter (fun x => !sameName x.1 row.1) ++ [row]) base

/-- Object.assign / object spread in createClient update an exact own key in
    its original position; differently cased spellings remain separate. -/
def setExact (row : String × Option String) : Rows → Rows
  | [] => [row]
  | x::xs => if x.1 == row.1 then row::xs else x::setExact row xs

def assign (base later : Rows) := later.foldl (fun acc row => setExact row acc) base

def envRows (raw : String) : Rows :=
  if raw.isEmpty then [] else (raw.splitOn "\n").foldl (fun acc line =>
    match line.splitOn ":" with
    | name::v::vs => setExact (JsText.trim name, some (JsText.trim (String.intercalate ":" (v::vs)))) acc
    | _ => acc) []

def prepared (paths : List String) (keep : String → Bool) (transform : Rows → Rows)
    (session auth request : Rows) : Rows :=
  let hs := merge (merge session auth) request
  if (buckets paths keep piHeaderEvent).any (fun xs => !xs.isEmpty) then transform hs else hs

theorem stock_header_selection (paths : List String) (keep : String → Bool) (transform : Rows → Rows)
    (session auth request : Rows) :
    prepared paths keep transform session auth request = merge (merge session auth) request := by
  have absent := unregistered_event_empty piHeaderEvent (by decide) paths keep
  simp [prepared,absent]

def hasValue (hs : Rows) (name : String) :=
  hs.any (fun row => sameName row.1 name && (row.2.any (fun v => !(JsText.trim v).isEmpty)))

def clientKey (key : Option String) (hs : Rows) : Option String :=
  if !(key.getD "").isEmpty then key
  else if hasValue hs piHeaderPrimary || hasValue hs piHeaderGateway then some piHeaderFallback
  else none

def last (name : String) (rows : Rows) : Setting :=
  rows.foldl (fun acc row => if sameName row.1 name then some row.2 else acc) none

private theorem fold_unrelated (name : String) (xs : Rows) (initial : Setting)
    (different : ∀ p ∈ xs, sameName p.1 name = false) :
    xs.foldl (fun acc p => if sameName p.1 name then some p.2 else acc) initial = initial := by
  induction xs generalizing initial with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons,different x (by simp),Bool.false_eq_true,ite_false]
    exact ih initial (fun p h => different p (List.mem_cons_of_mem _ h))

/-- The final matching own property in enumeration order determines the SDK
    field, even if its spelling differs from an earlier property. -/
theorem last_matching (name spelling : String) (value : Option String) (before after : Rows)
    (matchName : sameName spelling name = true) (finalMatch : ∀ p ∈ after, sameName p.1 name = false) :
    last name (before ++ (spelling,value)::after) = some value := by
  simp only [last,List.foldl_append,List.foldl_cons,matchName,ite_true]
  exact fold_unrelated name after _ finalMatch

def choose (prior next : Setting) : Setting := next.orElse fun _ => prior

/-- Every candidate for a projected SDK field is validated when its layer is
    processed, including candidates later overwritten in buildHeaders. -/
def valid (name : String) (rows : Rows) :=
  rows.all (fun row => !sameName row.1 name || row.2.all (fun v => (FilesTransport.headerValue v).isSome))

def normalize (chosen : Setting) : Setting := chosen.map (fun v => v.bind FilesTransport.headerValue)

def allowed (auth secondary : Setting) :=
  let nonempty := fun (s : Setting) => s.join.any (fun v => !v.isEmpty)
  piHeaderAccept (nonempty auth) (nonempty secondary) (auth == some none) (secondary == some none)

structure Input where
  paths : List String
  keep : String → Bool
  transform : Rows → Rows
  session : Rows
  resolved : Rows
  request : Rows
  identity : Rows
  model : Rows
  affinity : Rows
  customEnv : String
  optionKey : Option String
  resolvedKey : Option String

def inputs (i : Input) := prepared i.paths i.keep i.transform i.session i.resolved i.request

def defaults (i : Input) := assign (assign (assign i.identity i.model) i.affinity) (inputs i)

/-- Unlike plain object assignment, buildHeaders processes case aliases in
    enumeration order and clears on null. The SDK environment layer precedes
    Pi's defaultHeaders. The stock POST adds only non-authentication body headers. -/
def configured (i : Input) (name : String) :=
  choose (last name (envRows i.customEnv)) (last name (defaults i))

def candidate (i : Input) := clientKey (i.optionKey.orElse fun _ => i.resolvedKey) (inputs i)

def field (i : Input) (key name : String) : Setting :=
  let bearer := if sameName name piHeaderPrimary then some (some (piHeaderBearer key)) else none
  normalize (choose bearer (configured i name))

def admitted (i : Input) (key : String) :=
  (FilesTransport.headerValue (piHeaderBearer key)).isSome &&
    [piHeaderPrimary,"api-key"].all (fun name => valid name (envRows i.customEnv) && valid name (defaults i)) &&
    allowed (field i key piHeaderPrimary) (field i key "api-key")

def wire (i : Input) : Option (Option String) :=
  (candidate i).bind fun key => if admitted i key then some (field i key piHeaderPrimary).join else none

theorem wire_iff (i : Input) (auth : Option String) : wire i = some auth ↔
    ∃ key, candidate i = some key ∧ admitted i key = true ∧ (field i key piHeaderPrimary).join = auth := by
  cases e : candidate i with
  | none => simp [wire,e]
  | some key => cases ok : admitted i key <;> simp [wire,e,ok]

/-- Successful header projection with no configured Authorization override
    identifies both the selected client credential and normalized bearer. -/
theorem default_bearer (i : Input) (v : Option String)
    (empty : configured i piHeaderPrimary = none) (emitted : wire i = some v) :
    ∃ key, candidate i = some key ∧ FilesTransport.headerValue ("Bearer " ++ key) = v := by
  obtain ⟨key,picked,_,eq⟩ := (wire_iff ..).mp emitted
  exact ⟨key,picked,by simpa [field,choose,empty,sameName,normalize,piHeaderBearer] using eq⟩

theorem configured_authority (i : Input) (k : String) (value : Option String)
    (present : configured i piHeaderPrimary = some value) :
    (field i k piHeaderPrimary).join = value.bind FilesTransport.headerValue := by
  simp [field,choose,present,normalize]

/-- Redirect processing only preserves a present Authorization value on the
    original origin, including when a permitted header override supplied it. -/
theorem redirect_authority (i : Input) (auth : Option String) (sent : wire i = some auth)
    (body : String) (rs : List PiRedirect.Reply) (h : Hop) (value : String)
    (reached : h ∈ hops ⟨stock.destination,"POST",auth,some body⟩ piRedirectLimit.toNat rs)
    (onWire : h.auth = some value) : h.target.origin = stock.destination.origin ∧
      ∃ key, candidate i = some key ∧ (field i key piHeaderPrimary).join = some value := by
  obtain ⟨key,picked,_,effective⟩ := (wire_iff ..).mp sent
  cases auth with
  | some token =>
    have bound : within stock.destination.origin token ⟨stock.destination,"POST",some token,some body⟩ := by simp [within]
    obtain ⟨origin,rfl⟩ := all_hops_bound _ _ _ _ _ bound h reached value onWire
    exact ⟨origin,key,picked,effective⟩
  | none =>
    have absent := absent_header_stays_absent _ rs piRedirectLimit.toNat rfl h reached
    rw [absent] at onWire
    contradiction

theorem override_on_send (i : Input) (setting v : Option String)
    (configuredValue : configured i piHeaderPrimary = some setting) (sent : wire i = some v) :
    v = setting.bind FilesTransport.headerValue := by
  obtain ⟨key,_,_,eq⟩ := (wire_iff ..).mp sent
  exact eq.symm.trans (configured_authority i key setting configuredValue)

theorem last_default_wins (i : Input) (name : String) (value observed : Option String)
    (before after : Rows) (order : defaults i = before ++ (name,value)::after)
    (matchName : sameName name piHeaderPrimary = true)
    (lastOne : ∀ p ∈ after, sameName p.1 piHeaderPrimary = false) (sent : wire i = some observed) :
    observed = value.bind FilesTransport.headerValue := by
  apply override_on_send i value observed _ sent
  rw [configured,order,last_matching _ _ _ _ _ matchName lastOne]
  rfl

/-- Default physical OpenAI route using the credential store, without
    OPENAI_CUSTOM_HEADERS, model/request overrides, or an external extension. -/
def fresh (key : Option String) (agent : String) (paths : List String) (keep : String → Bool)
    (session : Option String) : Input :=
  ⟨paths,keep,id,[],[],[],[("User-Agent",some agent)],[],
    session.toList.flatMap (fun s => [("session-id",some s),("x-client-request-id",some s)]),"",none,key⟩

private theorem fresh_config (key : Option String) (agent : String) (paths : List String)
    (keep : String → Bool) (session : Option String) :
    configured (fresh key agent paths keep session) piHeaderPrimary = none := by
  have agentName : "User-Agent".toLower ≠ "authorization".toLower := by decide +kernel
  have sessionName : "session-id".toLower ≠ "authorization".toLower := by decide +kernel
  have requestName : "x-client-request-id".toLower ≠ "authorization".toLower := by decide +kernel
  cases session <;> simp_all [configured,defaults,inputs,fresh,stock_header_selection,merge,assign,setExact,
    last,envRows,choose,sameName,piHeaderPrimary]

private theorem fresh_candidate (key : Option String) (agent : String) (paths : List String)
    (keep : String → Bool) (session : Option String) (k : String)
    (got : candidate (fresh key agent paths keep session) = some k) : key = some k := by
  cases key with
  | none => simp [candidate,fresh,inputs,stock_header_selection,merge,clientKey,hasValue] at got
  | some v =>
    by_cases empty : v.isEmpty <;>
      simp_all [candidate,fresh,inputs,stock_header_selection,merge,clientKey,hasValue]

/-- A successful credential-bearing hop of the stock request identifies the
    credential returned by the store and its normalized wire representation. -/
theorem fresh_hop_from_store (won : Bool) (c : PiRotation.Call) (locked : Option PiOAuth.Stored)
    (agent : String) (paths : List String) (keep : String → Bool) (session auth : Option String)
    (sent : wire (fresh (PiRotation.access won c locked) agent paths keep session) = some auth)
    (body : String) (rs : List PiRedirect.Reply) (h : Hop) (v : String)
    (hit : h ∈ hops ⟨stock.destination,"POST",auth,some body⟩ piRedirectLimit.toNat rs)
    (observed : h.auth = some v) :
    h.target.origin = stock.destination.origin ∧ won = false ∧
      ∃ key, PiRotation.access won c locked = some key ∧ FilesTransport.headerValue ("Bearer " ++ key) = some v := by
  obtain ⟨origin,k,pick,fieldEq⟩ := redirect_authority _ auth sent body rs h v hit observed
  have source := fresh_candidate _ _ _ _ _ _ pick
  refine ⟨origin,((PiRotation.delivered_source ..).mp source).1,k,source,?_⟩
  simpa [field,choose,fresh_config,sameName,normalize,piHeaderBearer] using fieldEq

/-- On every adapter attempt the authorization in the earlier transport model
    agrees with the successful SDK header construction from the same store. -/
theorem fresh_retries_agree (serialize : Bool → String) (won : Bool) (c : PiRotation.Call)
    (locked : Option PiOAuth.Stored) (budget : Nat) (failures : List PiDeepSeek.Failure)
    (packet : PiDeepSeek.Packet) (attempt : packet ∈ attempts stock serialize won c locked budget failures)
    (agent : String) (paths : List String) (keep : String → Bool) (session auth : Option String)
    (sent : wire (fresh (PiRotation.access won c locked) agent paths keep session) = some auth) :
    auth = some packet.authorization := by
  obtain ⟨key,resolved,made⟩ := (attempt_iff ..).mp attempt
  obtain ⟨_,header,normalized,rfl⟩ := (packet_iff ..).mp made
  obtain ⟨selected,picked,eq⟩ := default_bearer _ auth (fresh_config ..) sent
  have source := fresh_candidate _ _ _ _ _ _ picked
  rw [resolved] at source
  cases source
  exact eq.symm.trans normalized

end HarnessSecurity.PiAuthHeaders
