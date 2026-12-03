import PiDeepSeek
import «PiRedirectProgram.types»

namespace HarnessSecurity.PiRedirect
open Pure PiDeepSeek

/-- WHATWG URL outputs for an HTTP(S) origin; default ports are normalized. -/
structure Origin where
  protocol : String
  hostname : String
  port : String
  deriving Repr, DecidableEq
structure Target where
  origin : Origin
  pathQuery : String
  deriving Repr, DecidableEq
structure Hop where
  target : Target
  verb : String
  auth : Option String
  body : Option String
  deriving Repr, DecidableEq
structure Reply where
  status : Int
  /-- A resolved HTTP(S) location admitted by the remaining Fetch guards,
      before any proxy or socket delivery. A terminal response has no target. -/
  nextTarget : Option Target
  deriving Repr, DecidableEq

def api : Target := ⟨⟨piDsScheme,piDsHostname,piDsPort⟩,piDsResource⟩
def initial (p : Packet) : Hop := ⟨api,p.verb,some p.authorization,some p.body⟩

def follow (s : Hop) (r : Reply) : Option Hop := do
  guard (piRedirectStatus r.status)
  let dst ← r.nextTarget
  let get := piRedirectGet r.status s.verb
  return ⟨dst, if get then "GET" else s.verb,
    if s.target.origin = dst.origin then s.auth else none,
    if get then none else s.body⟩

def hops (s : Hop) : Nat → List Reply → List Hop
  | n+1, r::rs => s :: (follow s r).toList.flatMap (fun q => hops q n rs)
  | _, _ => [s]

def within (origin : Origin) (grant : String) (s : Hop) : Prop :=
  ∀ value, s.auth = some value → s.target.origin = origin ∧ value = grant

theorem follow_preserves_authority (root : Origin) (grant : String) (s q : Hop) (r : Reply)
    (bound : within root grant s) (step : follow s r = some q) : within root grant q := by
  cases r with | mk status dst =>
    cases dst with
    | none => simp [follow] at step
    | some dst =>
      by_cases h : piRedirectStatus status <;> simp [follow,h] at step
      subst q
      by_cases same : s.target.origin = dst.origin
      · intro v hv
        have b := bound v (by simpa [same] using hv)
        exact ⟨same.symm.trans b.1,b.2⟩
      · simp [within,same]

theorem all_hops_bound (root : Origin) (grant : String) (s : Hop) (n : Nat) (rs : List Reply)
    (bound : within root grant s) : ∀ q ∈ hops s n rs, within root grant q := by
  induction n generalizing s rs with
  | zero => simpa [hops] using bound
  | succ n ih =>
    cases rs with
    | nil => simpa [hops] using bound
    | cons r rs =>
      intro q h
      rcases List.mem_cons.mp h with rfl | tail
      · exact bound
      · obtain ⟨p,step,member⟩ := List.mem_flatMap.mp tail
        exact ih _ _ (follow_preserves_authority _ _ _ _ _ bound (by simpa using step)) q member

theorem hop_bound (s : Hop) (n : Nat) (rs : List Reply) : (hops s n rs).length ≤ n+1 := by
  induction n generalizing s rs with
  | zero => simp [hops]
  | succ n ih =>
    cases rs with
    | nil => simp [hops]
    | cons r rs =>
      cases h : follow s r with
      | none => simp [hops,h]
      | some q => simpa [hops,h] using ih q rs

theorem cross_origin_removes_header (s : Hop) (dst : Target) (code : Int)
    (diff : s.target.origin ≠ dst.origin) (red : piRedirectStatus code = true) :
    ((follow s ⟨code,some dst⟩).map Hop.auth) = some none := by simp [follow,red,diff]

theorem absent_header_stays_absent (s : Hop) (rs : List Reply) (n : Nat) (absent : s.auth = none) :
    ∀ q ∈ hops s n rs, q.auth = none := by
  induction n generalizing s rs with
  | zero => simpa [hops] using absent
  | succ n ih =>
    cases rs with
    | nil => simpa [hops] using absent
    | cons r rs =>
      intro q member
      rcases List.mem_cons.mp member with rfl | tail
      · exact absent
      · obtain ⟨next,step,hm⟩ := List.mem_flatMap.mp tail
        apply ih next rs _ q hm
        have step' : follow s r = some next := by simpa using step
        cases r with | mk status dest =>
          cases dest <;> by_cases ok : piRedirectStatus status <;> simp [follow,ok,absent] at step'
          subst next
          simp

theorem rewritten_body_stays_absent (s : Hop) (rs : List Reply) (n : Nat) (absent : s.body = none) :
    ∀ q ∈ hops s n rs, q.body = none := by
  induction n generalizing s rs with
  | zero => simpa [hops] using absent
  | succ n ih =>
    cases rs with
    | nil => simpa [hops] using absent
    | cons r rs =>
      intro q member
      rcases List.mem_cons.mp member with rfl | tail
      · exact absent
      · obtain ⟨next,step,hm⟩ := List.mem_flatMap.mp tail
        apply ih next rs _ q hm
        have step' : follow s r = some next := by simpa using step
        cases r with | mk status dest =>
          cases dest <;> by_cases ok : piRedirectStatus status <;> simp [follow,ok,absent] at step'
          subst next
          simp

theorem initial_target_matches_request (model body : String) (store : String → Record)
    (env : String → Option String) (p : Packet) (sent : firstHop model body store env = some p) :
    p.url = api.origin.protocol ++ "//" ++ api.origin.hostname ++ api.pathQuery ∧ api.origin.port = "" := by
  obtain ⟨_,_,_,_,_,rfl⟩ := (first_hop_exact ..).mp sent
  constructor <;> rfl

theorem same_origin_307_preserves_path_change (p : Packet) (path : String) :
    follow (initial p) ⟨307,some ⟨api.origin,path⟩⟩ =
      some ⟨⟨api.origin,path⟩,p.verb,some p.authorization,some p.body⟩ := by
  simp [follow,initial,piRedirectStatus,piRedirectGet]

theorem all_retries_and_redirects_bind_credential (model body : String) (store : String → Record)
    (env : String → Option String) (budget : Nat) (failures : List Failure) (p : Packet)
    (sent : p ∈ dispatch model body store env budget failures) (rs : List Reply) (q : Hop)
    (wire : q ∈ hops (initial p) piRedirectLimit.toNat rs) (v : String) (present : q.auth = some v) :
    q.target.origin = api.origin ∧ ∃ g, resolve store env = some g ∧
      FilesTransport.headerValue ("Bearer " ++ g.key) = some v := by
  obtain ⟨g,auth,granted,normalized,rfl⟩ := every_dispatch_uses_selected_grant _ _ _ _ _ _ _ sent
  have bound : within api.origin auth (initial ⟨piDsUrl,piDsVerb,auth,piDsContentType,body⟩) := by
    simp [within,initial]
  have b := all_hops_bound _ _ _ _ _ bound q wire v present
  exact ⟨b.1,g,granted,b.2.symm ▸ normalized⟩

def eraseAuth (s : Hop) : Hop := {s with auth := none}

theorem follow_public (s : Hop) (r : Reply) :
    (follow s r).map eraseAuth = follow (eraseAuth s) r := by
  cases r with | mk status dst =>
    cases dst with
    | none => simp [follow]
    | some dst =>
      by_cases ok : piRedirectStatus status
      · by_cases same : s.target.origin = dst.origin <;> simp [eraseAuth,follow,ok,same] <;> exact ⟨rfl,rfl⟩
      · simp [follow,ok]

theorem redirected_public_trace (s : Hop) (n : Nat) (rs : List Reply) :
    (hops s n rs).map eraseAuth = hops (eraseAuth s) n rs := by
  induction n generalizing s rs with
  | zero => simp [hops]
  | succ n ih =>
    cases rs with
    | nil => simp [hops]
    | cons r rest =>
      have same := follow_public s r
      cases step : follow s r with
      | none => simp [step] at same; simp [hops,step,← same]
      | some q => simp [step] at same; simp [hops,step,← same,ih]

theorem substitution_preserves_redirect_destinations_and_bodies (model body : String)
    (s t : String → Record) (e f : String → Option String) (p q : Packet)
    (first : firstHop model body s e = some p) (second : firstHop model body t f = some q)
    (rs : List Reply) :
    (hops (initial p) piRedirectLimit.toNat rs).map eraseAuth =
    (hops (initial q) piRedirectLimit.toNat rs).map eraseAuth := by
  obtain ⟨_,_,_,_,_,rfl⟩ := (first_hop_exact ..).mp first
  obtain ⟨_,_,_,_,_,rfl⟩ := (first_hop_exact ..).mp second
  rw [redirected_public_trace, redirected_public_trace]
  rfl

end HarnessSecurity.PiRedirect
