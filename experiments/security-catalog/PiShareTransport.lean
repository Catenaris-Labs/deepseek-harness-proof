import PiShare
import PiShareTransportData
import PiOAuthTransport

namespace HarnessSecurity.PiShareTransport
open PiShare PiRedirect

def endpoint : Target :=
  ⟨⟨PiShareTransportData.scheme,PiShareTransportData.host,PiShareTransportData.port⟩,
    PiShareTransportData.pathQuery⟩

theorem first_destination :
    endpoint.origin = ⟨"https:","radius.pi.dev",""⟩ ∧
    PiShareData.endpoint = endpoint.origin.protocol ++ "//" ++ endpoint.origin.hostname ++ endpoint.pathQuery := by
  decide

/-- The request body is a Buffer. Its contents are constant across retained-body
    hops. The tag records presence; payloads below attach the original byte list. -/
def seed (r : Post) (auth : String) : Hop := ⟨endpoint,r.verb,some auth,some ""⟩

def header (r : Post) :=
  (r.headers.lookup "Authorization").bind FilesTransport.headerValue

def trace (r : Post) (n : Nat) (rs : List PiRedirect.Reply) :=
  (header r).toList.flatMap fun v => hops (seed r v) n rs

def payloads (r : Post) (n : Nat) (rs : List PiRedirect.Reply) : List (Target × List UInt8) :=
  (PiOAuthTransport.formSends (trace r n rs)).map fun (dst,_) => (dst,r.body)

theorem normalized_header (key : String) (bytes : List UInt8) :
    header (post key bytes) = FilesTransport.headerValue (PiShareData.scheme ++ key) := rfl

theorem rejected_header (r : Post) (h : header r = none) (n : Nat) (rs : List PiRedirect.Reply) :
    trace r n rs = [] := by simp [trace,h]

private theorem dispatch_trace (r : Post) (v : String) (n : Nat) (rs : List PiRedirect.Reply)
    (ok : header r = some v) : trace r n rs = hops (seed r v) n rs := by simp [trace,ok]

theorem hop_provenance (text d : String) (s : Host) (p : Page) (h : PiExport.Header) (m : Metadata)
    (rows : List Lean.Json) (leaf : String) (fuel : Nat) (r : Post)
    (submitted : .radius r ∈ submit text d s p h m rows leaf fuel)
    (rs : List PiRedirect.Reply) (q : Hop) (v : String)
    (seen : q ∈ trace r Pure.piRedirectLimit.toNat rs) (auth : q.auth = some v) :
    text = "/share" ∧ q.target.origin = endpoint.origin ∧
    ∃ a key, s.provider = true ∧ s.reply = some a ∧ credential a = some key ∧
      FilesTransport.headerValue (PiShareData.scheme ++ key) = some v ∧ s.readback = some r.body := by
  obtain ⟨cmd,_,_,a,key,b,_,provider,reply,cred,_,bytes,rfl,_⟩ := radius_origin text d s p h m rows leaf fuel r submitted
  cases norm : header (post key b) with
  | none => simp [trace,norm] at seen
  | some value =>
    have member : q ∈ hops (seed (post key b) value) Pure.piRedirectLimit.toNat rs := by
      simpa [trace,norm] using seen
    have initial : within endpoint.origin value (seed (post key b) value) := by simp [within,seed]
    obtain ⟨origin,rfl⟩ := all_hops_bound _ _ _ _ _ initial q member v auth
    exact ⟨cmd,origin,a,key,provider,reply,cred,by simpa [normalized_header] using norm,bytes⟩

theorem byte_destinations (key : String) (b : List UInt8) (n : Nat) (rs : List PiRedirect.Reply) :
    payloads (post key b) n rs =
      if (header (post key b)).isSome then
        (PiOAuthTransport.destinations endpoint n rs).map (fun dst => (dst,b))
      else [] := by
  cases norm : header (post key b) with
  | none => simp [payloads,trace,norm,PiOAuthTransport.formSends]
  | some v =>
    have fields := PiOAuthTransport.post_form_destinations (seed (post key b) v) "" n rs rfl rfl
    unfold payloads
    rw [dispatch_trace _ _ _ _ norm,fields]
    simp [List.map_map,Function.comp_def]
    rfl

theorem readback_recipients_iff (allow : Target → Prop) (key : String) (b : List UInt8)
    (n : Nat) (rs : List PiRedirect.Reply) (v : String) (valid : header (post key b) = some v) :
    (∀ dst bytes, (dst,bytes) ∈ payloads (post key b) n rs → allow dst ∧ bytes = b) ↔
      (∀ dst ∈ PiOAuthTransport.destinations endpoint n rs, allow dst) := by
  rw [byte_destinations]
  simp [valid]

/-- If the JSONL read still equals the encoded active-branch export, every
    dispatch carrying bytes has that branch and the same trailing metadata. -/
theorem shared_branch_at_recipient (text d : String) (s : Host) (p : Page) (h : PiExport.Header)
    (m : Metadata) (rows : List Lean.Json) (leaf : String) (fuel : Nat) (r : Post)
    (written : List UInt8) (decode : List UInt8 → Option (List Lean.Json))
    (encoding : decode written = packet h m rows leaf fuel) (stable : s.readback = some written)
    (sent : .radius r ∈ submit text d s p h m rows leaf fuel) (rs : List PiRedirect.Reply)
    (dst : Target) (bytes : List UInt8) (dispatch : (dst,bytes) ∈ payloads r Pure.piRedirectLimit.toNat rs) :
    ∃ back, PiBranchFile.walk (rows.foldl PiBranchFile.indexEntry (fun _ => none)) fuel leaf = some back ∧
      decode bytes = some ((PiExport.newHeader h :: PiExport.reparent .null back.reverse) ++
        [trailing h m ((back.head?.map (Fork.val · "id")).getD .null)]) := by
  obtain ⟨_,_,pair⟩ := List.mem_map.mp dispatch
  have eq : r.body = bytes := congrArg Prod.snd pair
  rw [← eq]
  exact radius_body_of_original_file text d s p h m rows leaf fuel r written decode encoding stable sent

theorem rotated_credentials (l r : String) (b : List UInt8) (n : Nat) (rs : List PiRedirect.Reply)
    (lv rv : String) (hl : header (post l b) = some lv) (hr : header (post r b) = some rv) :
    (trace (post l b) n rs).map eraseAuth = (trace (post r b) n rs).map eraseAuth ∧
    payloads (post l b) n rs = payloads (post r b) n rs := by
  constructor
  · rw [dispatch_trace _ _ _ _ hl, dispatch_trace _ _ _ _ hr, redirected_public_trace, redirected_public_trace]
    rfl
  · simp [byte_destinations,hl,hr]

end HarnessSecurity.PiShareTransport
