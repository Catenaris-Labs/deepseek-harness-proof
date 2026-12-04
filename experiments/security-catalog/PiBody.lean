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
  let effort := getConfigurationUpdateEffort ops signed r.model (readOptions options) r.compat
  buildParams ops signed r.model r.context (readOptions options) r.compat r.grammar effort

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
  have reads : readOptions a = readOptions b := by
    unfold readOptions
    unfold publicAgreement at agree
    simp (disch := decide) only [agree]
  unfold record
  rw [reads]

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

end HarnessSecurity.PiBody
