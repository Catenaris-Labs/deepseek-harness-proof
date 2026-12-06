import PiRuntimeOverlay
import «PiRequestKeyProgram.types»

namespace HarnessSecurity.PiRequestKey
open PiDeepSeek PiRuntimeOverlay

/-- The request-local value denotes the selected provider's named environment
    field. Other fields never enter the default DeepSeek key resolver. -/
structure Request where
  explicit : Option String
  localEnv : Option String
  deriving Repr

structure Selection where
  diskRead : Bool
  hostEnvRead : Bool
  grant : Option Grant
  deriving Repr

def scopedValue (localValue hostValue : Option String) : Option String :=
  if Pure.rqUseEnv (localValue.getD "") then localValue else hostValue

def scopedEnv (localValue : Option String) (host : String → Option String) (name : String) :=
  if name = Pure.piDsEnv then scopedValue localValue (host name) else host name

def fallback (diskRead : Bool) (localValue hostValue : Option String) : Selection :=
  ⟨diskRead, !Pure.rqUseEnv (localValue.getD ""),
   ambient (fun _ => scopedValue localValue hostValue)⟩

def choose (diskRead : Bool) (record : Record) (localValue ambientValue : Option String) : Selection :=
  match record with
  | .other | .readError => ⟨diskRead,false,none⟩
  | .key k =>
    if Pure.rqUseCredential k then ⟨diskRead,false,some ⟨"stored credential",k⟩⟩
    else fallback diskRead localValue ambientValue
  | .absent => fallback diskRead localValue ambientValue

def consultsStore (r : Request) := !Pure.rqExplicit r.explicit.isSome true

def selectKey (r : Request) (slots : Slots) (disk : String → Record) (host : String → Option String) : Selection :=
  let ambientValue := host Pure.piDsEnv
  if !consultsStore r then
    choose false (.key (r.explicit.getD "")) r.localEnv ambientValue
  else
    match plan slots Pure.piDsProvider with
    | .runtime k => choose false (.key k) r.localEnv ambientValue
    | .backing p => choose true (disk p) r.localEnv ambientValue

def prepared (r : Request) (s : Selection) : Option String :=
  s.grant.map fun g => Pure.rqPrepared r.explicit.isSome (r.explicit.getD "") g.key

/-- getClientApiKey receives the prepared key. Default model and caller
    headers supply no independent authorization header. -/
def firstPacket (model body : String) (r : Request) (s : Selection) : Option Packet := do
  guard (model ∈ Pure.piDsModels)
  let k ← prepared r s
  guard (Pure.rqClientKey k)
  let header ← FilesTransport.headerValue (Pure.piDsBearer k)
  return ⟨Pure.piDsUrl,Pure.piDsVerb,header,Pure.piDsContentType,body⟩

def requests (model body : String) (r : Request) (slots : Slots) (disk : String → Record)
    (host : String → Option String) (budget : Nat) (errors : List Failure) : List Packet :=
  (firstPacket model body r (selectKey r slots disk host)).toList.flatMap fun p => sends p budget errors

theorem explicit_skips_all_stores (k : String) (localValue : Option String)
    (s : Slots) (d : String → Record) (h : String → Option String) :
    consultsStore ⟨some k,localValue⟩ = false ∧ (selectKey ⟨some k,localValue⟩ s d h).diskRead = false := by
  refine ⟨rfl,?_⟩
  change (choose false (.key k) localValue (h Pure.piDsEnv)).diskRead = false
  cases hk : Pure.rqUseCredential k <;> simp [choose,fallback,hk]

theorem explicit_wins (k : String) (nonempty : k ≠ "") (localValue : Option String)
    (s : Slots) (d : String → Record) (h : String → Option String) :
    selectKey ⟨some k,localValue⟩ s d h = ⟨false,false,some ⟨"stored credential",k⟩⟩ := by
  simp [selectKey, consultsStore, choose, Pure.rqExplicit, Pure.rqUseCredential, nonempty]

theorem empty_explicit_never_sent (localValue : Option String) (model body : String)
    (s : Slots) (d : String → Record) (h : String → Option String) (budget : Nat) (errors : List Failure) :
    requests model body ⟨some "",localValue⟩ s d h budget errors = [] := by
  let r : Request := ⟨some "",localValue⟩
  change (firstPacket model body r (selectKey r s d h)).toList.flatMap _ = []
  have hp : firstPacket model body r (selectKey r s d h) = none := by
    cases hg : (selectKey r s d h).grant <;> by_cases hm : model ∈ Pure.piDsModels <;>
      simp [firstPacket,prepared,hg,hm,r,Pure.rqPrepared,Pure.rqClientKey] at *
  rw [hp]
  rfl

/-- Changing the runtime overlay, backing credential and both possible
    environment inputs preserves *all* SDK attempts for an explicit key,
    including the empty-key refusal. -/
theorem explicit_isolates_fetch (k model body : String) (la lb : Option String)
    (sa sb : Slots) (da db : String → Record) (ha hb : String → Option String)
    (n : Nat) (errors : List Failure) :
    requests model body ⟨some k,la⟩ sa da ha n errors =
    requests model body ⟨some k,lb⟩ sb db hb n errors := by
  by_cases empty : k = ""
  · subst k; rw [empty_explicit_never_sent,empty_explicit_never_sent]
  · simp [requests,explicit_wins k empty,firstPacket,prepared,Pure.rqPrepared]

private theorem scoped_grant (diskRead : Bool) (record : Record) (localValue : Option String)
    (host : String → Option String) :
    (choose diskRead record localValue (host Pure.piDsEnv)).grant =
      resolve (fun _ => record) (scopedEnv localValue host) := by
  cases record with
  | readError | other => rfl
  | absent => simp [choose,resolve,fallback,ambient,scopedEnv]
  | key k =>
    by_cases e : k = "" <;> simp [choose,resolve,e,Pure.rqUseCredential,fallback,ambient,scopedEnv]

theorem inherited_resolution (l : Option String) (slots : Slots) (disk : String → Record)
    (host : String → Option String) :
    (selectKey ⟨none,l⟩ slots disk host).grant =
      resolve (effective slots disk) (scopedEnv l host) := by
  cases hp : plan slots Pure.piDsProvider with
  | runtime k =>
    simpa [selectKey,consultsStore,Pure.rqExplicit,hp,resolve,effective,finish] using scoped_grant false (.key k) l host
  | backing p =>
    simpa [selectKey,consultsStore,Pure.rqExplicit,hp,resolve,effective,finish] using scoped_grant true (disk p) l host

/-- All existing overlay, retry and redirect theorems apply on the ordinary
    branch, with a request-local environment layered over the host lookup. -/
theorem inherited_requests (l : Option String) (model body : String) (slots : Slots)
    (disk : String → Record) (host : String → Option String) (n : Nat) (errors : List Failure) :
    requests model body ⟨none,l⟩ slots disk host n errors =
      dispatch model body (effective slots disk) (scopedEnv l host) n errors := by
  let env := scopedEnv l host
  have hg := inherited_resolution l slots disk host
  change (selectKey ⟨none,l⟩ slots disk host).grant = resolve (effective slots disk) env at hg
  change _ = dispatch model body (effective slots disk) env n errors
  cases res : resolve (effective slots disk) env with
  | none =>
    by_cases hm : model ∈ Pure.piDsModels <;> simp [requests,dispatch,firstPacket,firstHop,prepared,hg,res,hm]
  | some g =>
    have nonempty : g.key ≠ "" := by
      rcases selected_material _ _ g res with h | h
      · simpa using h.2.1
      · simpa using h.2.2.1
    by_cases hm : model ∈ Pure.piDsModels <;>
      simp [requests,dispatch,firstPacket,firstHop,prepared,hg,res,hm,Pure.rqPrepared,Pure.rqClientKey,nonempty]

theorem one_target (model body : String) (r : Request) (s : Slots) (d : String → Record)
    (h : String → Option String) (budget : Nat) (errors : List Failure) (p : Packet)
    (sent : p ∈ requests model body r s d h budget errors) (rs : List PiRedirect.Reply)
    (q : PiRedirect.Hop) (wire : q ∈ PiRedirect.hops (PiRedirect.initial p) Pure.piRedirectLimit.toNat rs)
    (value : String) (present : q.auth = some value) :
    q.target.origin = PiRedirect.api.origin ∧ ∃ k, prepared r (selectKey r s d h) = some k ∧
      k ≠ "" ∧ FilesTransport.headerValue (Pure.piDsBearer k) = some value := by
  obtain ⟨first,hfirst,hmem⟩ := List.mem_flatMap.mp sent
  obtain rfl := each_attempt_same _ _ _ _ hmem
  have made : firstPacket model body r (selectKey r s d h) = some p := by simpa using hfirst
  cases hk : prepared r (selectKey r s d h) with
  | none => simp [firstPacket,hk] at made
  | some k =>
    by_cases hm : model ∈ Pure.piDsModels <;> by_cases valid : Pure.rqClientKey k <;>
      simp [firstPacket,hm,hk,valid] at made
    cases hv : FilesTransport.headerValue (Pure.piDsBearer k) with
    | none => simp [hv] at made
    | some header =>
      simp [hv] at made
      subst p
      have start : PiRedirect.within PiRedirect.api.origin header
          (PiRedirect.initial ⟨Pure.piDsUrl,Pure.piDsVerb,header,Pure.piDsContentType,body⟩) := by
        simp [PiRedirect.within,PiRedirect.initial]
      obtain ⟨dst,rfl⟩ := PiRedirect.all_hops_bound _ _ _ _ _ start q wire value present
      exact ⟨dst,k,rfl,by simpa [Pure.rqClientKey] using valid,hv⟩

theorem explicit_private_to_selected_origin (model body k : String) (localValue : Option String)
    (s : Slots) (d : String → Record) (h : String → Option String) (budget : Nat) (errors : List Failure)
    (p : Packet) (sent : p ∈ requests model body ⟨some k,localValue⟩ s d h budget errors)
    (rs : List PiRedirect.Reply) (q : PiRedirect.Hop)
    (wire : q ∈ PiRedirect.hops (PiRedirect.initial p) Pure.piRedirectLimit.toNat rs)
    (v : String) (present : q.auth = some v) :
    q.target.origin = PiRedirect.api.origin ∧ FilesTransport.headerValue (Pure.piDsBearer k) = some v := by
  obtain ⟨dst,x,selected,_,hdr⟩ := one_target _ _ _ _ _ _ _ _ _ sent _ _ wire _ present
  cases hg : (selectKey ⟨some k,localValue⟩ s d h).grant <;> simp [prepared,hg,Pure.rqPrepared] at selected
  subst x
  exact ⟨dst,hdr⟩

open PiRedirect

/-- A different-origin receiver sees all modeled request fields, including
    Authorization if present. Visibility excludes requests to the API origin. -/
def externalView (trace : List Hop) := trace.filter (fun h => h.target.origin != api.origin)

private theorem view_without_auth (xs : List Hop) (grant : String)
    (bound : ∀ x ∈ xs, within api.origin grant x) :
    externalView xs = externalView (xs.map eraseAuth) := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    have rest := ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    by_cases target : x.target.origin = api.origin
    · simpa [externalView,eraseAuth,target] using rest
    · have noAuth : x.auth = none := by
        cases hv : x.auth with
        | none => rfl
        | some v => exact False.elim (target ((bound x (by simp) v hv).1))
      have unchanged : eraseAuth x = x := by cases x; simp_all [eraseAuth]
      simpa [externalView,unchanged,target] using rest

private theorem packet_shape (m b : String) (r : Request) (s : Selection) (p : Packet)
    (made : firstPacket m b r s = some p) :
    ∃ header, p = ⟨Pure.piDsUrl,Pure.piDsVerb,header,Pure.piDsContentType,b⟩ := by
  by_cases hm : m ∈ Pure.piDsModels
  · cases hk : prepared r s with
    | none => simp [firstPacket,hm,hk] at made
    | some k =>
      cases ha : Pure.rqClientKey k <;> simp [firstPacket,hm,hk,ha] at made
      cases hv : FilesTransport.headerValue (Pure.piDsBearer k) <;> simp [hv] at made
      exact ⟨_,made.symm⟩
  · simp [firstPacket,hm] at made

/-- For each SDK attempt, changing the accepted credential leaves the entire
    different-origin observation equal on a fixed redirect history. -/
theorem external_hops_independent (model body : String) (a b : Request) (sa sb : Selection)
    (p q : Packet) (left : firstPacket model body a sa = some p)
    (right : firstPacket model body b sb = some q) (replies : List PiRedirect.Reply) (limit : Nat) :
    externalView (hops (initial p) limit replies) = externalView (hops (initial q) limit replies) := by
  obtain ⟨x,rfl⟩ := packet_shape _ _ _ _ _ left
  obtain ⟨y,rfl⟩ := packet_shape _ _ _ _ _ right
  have base (key : String) : within api.origin key
      (initial ⟨Pure.piDsUrl,Pure.piDsVerb,key,Pure.piDsContentType,body⟩) := by simp [within,initial]
  rw [view_without_auth _ x (all_hops_bound _ _ _ _ _ (base x)),
    view_without_auth _ y (all_hops_bound _ _ _ _ _ (base y)),
    redirected_public_trace,redirected_public_trace]
  rfl

end HarnessSecurity.PiRequestKey
