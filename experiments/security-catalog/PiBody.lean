import PiBodyCode
import PiResponses

namespace HarnessSecurity.PiBody
open Pure PiResponses PiRotation PiOAuth PiDeepSeek PiRedirect

structure Request where
  model : Value
  context : Value
  compat : Value
  grammar : Value

def record (ops : PublicOps) (r : Request) (options : Value) (signed : Bool) :=
  let effort := getConfigurationUpdateEffort ops.prompt signed r.model (readOptions ops.ambient options) r.compat
  buildParams ops.prompt signed r.model r.context (readOptions ops.ambient options) r.compat r.grammar effort

def credentialClass (r : Request) (options : Value) : Bool :=
  match r.model.get "provider", r.model.get "baseUrl", options.get "apiKey" with
  | .str provider,.str base,.str key => responseClass provider base true (key.startsWith responseKeyPrefix)
  | _,_,_ => false

def sourceRecord (ops : PublicOps) (r : Request) (options : Value) :=
  record ops r options (credentialClass r options)

theorem stock_record (ops : PublicOps) (r : Request) (opts : Value) (key : String)
    (provider : r.model.get "provider" = .str stock.provider)
    (base : r.model.get "baseUrl" = .str stock.base) (selected : opts.get "apiKey" = .str key) :
    sourceRecord ops r opts = record ops r opts (signedIn stock key) := by
  simp [sourceRecord,credentialClass,provider,base,selected,signedIn]

def publicAgreement (a b : Value) :=
  ∀ k ∈ Pure.responseBodyReads.toList, a.get k = b.get k

theorem body_from_public_fields (ops : PublicOps) (r : Request) (a b : Value)
    (agree : publicAgreement a b) (signed : Bool) :
    record ops r a signed = record ops r b signed := by
  have reads : readOptions ops.ambient a = readOptions ops.ambient b := by
    unfold readOptions effective
    unfold publicAgreement at agree
    simp (disch := decide) only [agree]
  unfold record
  rw [reads]

/-- Only the *resolved retention policy* from the scoped and ambient
    environments enters the body. The other environment variables may differ. -/
theorem environment_record (x y : PublicOps) (r : Request) (a b : Value)
    (prompt : x.prompt = y.prompt)
    (otherFields : ∀ k ∈ responseBodyReads.toList, k ≠ "env" → k ≠ "cacheRetention" → a.get k = b.get k)
    (retention : effective x.ambient a = effective y.ambient b)
    (signed : Bool) : record x r a signed = record y r b signed := by
  have reads : readOptions x.ambient a = readOptions y.ambient b := by
    unfold readOptions
    simp (disch := decide) only [retention,otherFields]
  simp only [record,prompt,reads]

theorem environment_private (x y : PublicOps) (r : Request) (a b : Value)
    (prompt : x.prompt = y.prompt)
    (otherFields : ∀ k ∈ responseBodyReads.toList, k ≠ "env" → k ≠ "cacheRetention" → a.get k = b.get k)
    (retention : effective x.ambient a = effective y.ambient b)
    (classEq : credentialClass r a = credentialClass r b) :
    sourceRecord x r a = sourceRecord y r b := by
  unfold sourceRecord
  rw [classEq,environment_record x y r a b prompt otherFields retention]

theorem explicit_retention (ambient : Ambient) (opts : Value)
    (chosen : (opts.get "cacheRetention").truth = true) :
    effective ambient opts = opts.get "cacheRetention" := by simp [effective,resolveCacheRetention,chosen]

theorem default_retention (ambient : Ambient) (opts : Value)
    (missing : (opts.get "cacheRetention").truth = false) :
    effective ambient opts =
      (if (envValue ambient (.str "PI_CACHE_RETENTION") (opts.get "env")).scalarEq (.str "long")
       then .str "long" else .str "short") := by
  cases h : (envValue ambient (.str "PI_CACHE_RETENTION") (opts.get "env")).scalarEq (.str "long") <;>
    simp only [effective,resolveCacheRetention,missing,h] <;> rfl

theorem node_retention (x y : Ambient) (nx : x.bun = false) (ny : y.bun = false)
    (a b : Value) (choice : a.get "cacheRetention" = b.get "cacheRetention")
    (scope : (a.get "env").get "PI_CACHE_RETENTION" = (b.get "env").get "PI_CACHE_RETENTION")
    (os : lookup (x.processEnv.getD []) "PI_CACHE_RETENTION" = lookup (y.processEnv.getD []) "PI_CACHE_RETENTION") :
    effective x a = effective y b := by
  have h := node_other_names_private x y nx ny "PI_CACHE_RETENTION" _ _ scope os
  simp only [effective,resolveCacheRetention,envValue,choice,h]
  rfl

/-- Replacing the two private entries in an ordinary options object preserves
    every field read by the generated public projection. -/
theorem replace_credentials (fields : List (String × Value)) (key headers : Value) :
    publicAgreement (.obj fields) (((Value.obj fields).put "apiKey" key).put "headers" headers) := by
  intro name member
  have keyOther : "apiKey" ≠ name := by rintro rfl; simp [responseBodyReads] at member
  have headerOther : "headers" ≠ name := by rintro rfl; simp [responseBodyReads] at member
  rw [Value.get_put_other ((Value.obj fields).put "apiKey" key) _ _ headers headerOther ⟨_,rfl⟩,
      Value.get_put_other _ _ _ _ keyOther ⟨_,rfl⟩]

theorem class_disclosure (ops : PublicOps) (r : Request) (a b : Value)
    (agree : publicAgreement a b) (ka kb : String)
    (same : ka.startsWith "sk-" = kb.startsWith "sk-") :
    (record ops r a (signedIn stock ka)).json = (record ops r b (signedIn stock kb)).json := by
  rw [stock_class,stock_class,same,body_from_public_fields ops r a b agree]

/-- For any observer of the completed record, changing an otherwise private
    token can distinguish two runs exactly when both the prefix classes and
    that observer's two class-specific results differ. Sampling overrides,
    transcript conversion, and final field omission are included in the result. -/
theorem source_observation_iff (observe : Value → α) (ops : PublicOps) (r : Request)
    (a b : Value) (agree : publicAgreement a b) :
    observe (sourceRecord ops r a) ≠ observe (sourceRecord ops r b) ↔
      credentialClass r a ≠ credentialClass r b ∧
      observe (record ops r a false) ≠ observe (record ops r a true) := by
  have eq : record ops r a = record ops r b := funext (body_from_public_fields ops r a b agree)
  unfold sourceRecord
  rw [← eq]
  cases credentialClass r a <;> cases credentialClass r b <;> simp [ne_comm]

/-- Bind the returned credential and the translated record to the body on
    each adapter attempt. Public body conversion happens before Fetch redirects. -/
theorem delivered_body (ops : PublicOps) (r : Request) (opts : Value) (encode : Value → String)
    (provider : r.model.get "provider" = .str stock.provider) (base : r.model.get "baseUrl" = .str stock.base)
    (c : Call) (locked : Option Stored) (key : String) (resolved : access false c locked = some key)
    (selected : opts.get "apiKey" = .str key) (budget : Nat) (errors : List Failure) (p : Packet)
    (sent : p ∈ attempts stock (fun s => encode (record ops r opts s)) false c locked budget errors) :
    p.body = encode (sourceRecord ops r opts) := by
  obtain ⟨k,h,made⟩ := (attempt_iff ..).mp sent
  rw [resolved] at h
  cases h
  obtain ⟨_,_,_,rfl⟩ := (packet_iff ..).mp made
  rw [stock_record ops r opts key provider base selected]

/-- Encoding receives the completed field record, with no credential or class
    argument of its own. It may preserve insertion order. -/
theorem through_retries (ops : PublicOps) (r : Request) (encode : Value → String)
    (opts opts' : Value) (agree : publicAgreement opts opts') (a b : Call) (la lb : Option Stored)
    (ka kb : String) (ga : access false a la = some ka) (gb : access false b lb = some kb)
    (pa pb : Packet) (sa : packet stock (fun s => encode (record ops r opts s)) ka = some pa)
    (sb : packet stock (fun s => encode (record ops r opts' s)) kb = some pb)
    (same : ka.startsWith "sk-" = kb.startsWith "sk-") (budget : Nat) (errors : List Failure)
    (rs : List PiRedirect.Reply) :
    let view := fun p => (hops (start stock p) piRedirectLimit.toNat rs).map eraseAuth
    (attempts stock (fun s => encode (record ops r opts s)) false a la budget errors).map view =
      (attempts stock (fun s => encode (record ops r opts' s)) false b lb budget errors).map view := by
  have eq : record ops r opts = record ops r opts' := funext (body_from_public_fields ops r opts opts' agree)
  rw [eq] at sa ⊢
  exact all_retries_public stock _ a b la lb ka kb ga gb pa pb sa sb (by simp [stock_class,same]) budget errors rs

theorem environment_through_retries (x y : PublicOps) (r : Request) (encode : Value → String)
    (opts opts' : Value) (prompt : x.prompt = y.prompt)
    (otherFields : ∀ k ∈ responseBodyReads.toList, k ≠ "env" → k ≠ "cacheRetention" → opts.get k = opts'.get k)
    (retention : effective x.ambient opts = effective y.ambient opts')
    (a b : Call) (la lb : Option Stored) (ka kb : String)
    (ga : access false a la = some ka) (gb : access false b lb = some kb)
    (pa pb : Packet) (sa : packet stock (fun s => encode (record x r opts s)) ka = some pa)
    (sb : packet stock (fun s => encode (record y r opts' s)) kb = some pb)
    (same : ka.startsWith "sk-" = kb.startsWith "sk-") (budget : Nat) (errors : List Failure)
    (rs : List PiRedirect.Reply) :
    let view := fun p => (hops (start stock p) piRedirectLimit.toNat rs).map eraseAuth
    (attempts stock (fun s => encode (record x r opts s)) false a la budget errors).map view =
      (attempts stock (fun s => encode (record y r opts' s)) false b lb budget errors).map view := by
  have eq := funext (environment_record x y r opts opts' prompt otherFields retention)
  rw [eq] at sa ⊢
  exact all_retries_public stock _ a b la lb ka kb ga gb pa pb sa sb (by simp [stock_class,same]) budget errors rs

end HarnessSecurity.PiBody
