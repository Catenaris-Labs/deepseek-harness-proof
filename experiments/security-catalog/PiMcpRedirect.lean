import PiMcpAuthority
import PiRedirect
import «PiMcpRedirectProgram.types»

namespace HarnessSecurity.PiMcpRedirect
open PiMcpAuthority PiRedirect

/-- Modes of the stock Streamable HTTP transport. POST receives the JSON
    serialization that the SDK passed to Fetch. GET and DELETE have no body. -/
inductive Operation where
  | post (json : String) | getStream | close
  deriving Repr, DecidableEq

def seed (op : Operation) (dst : Target) (authorization : String) : Hop :=
  match op with
  | .post json => ⟨dst,Pure.mcPostMethod,some authorization,some json⟩
  | .getStream => ⟨dst,Pure.mcStreamMethod,some authorization,none⟩
  | .close => ⟨dst,Pure.mcCloseMethod,some authorization,none⟩

/-- parts decomposes the serialized URL passed to Fetch. The redirect model
    consumes already resolved HTTP(S) locations that passed Fetch's guards. -/
def dispatches (parts : String → Option Target) (op : Operation) (sent : Option Send)
    (rs : List PiRedirect.Reply) : List Hop := (do
  let s ← sent
  let dst ← parts s.destination
  return hops (seed op dst s.authorization) Pure.piRedirectLimit.toNat rs).getD []

def disclosed (hs : List Hop) : List (Target × String) :=
  hs.filterMap fun h => h.auth.map fun v => (h.target,v)

private theorem empty_disclosure (h : Hop) (n : Nat) (rs : List PiRedirect.Reply) (no : h.auth = none) :
    disclosed (hops h n rs) = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro q mem
  simp [absent_header_stays_absent h rs n no q mem]

/-- The bearer goes to exactly the initial contiguous same-origin prefix.
    A later redirect back to the original origin does not restore it. -/
theorem exact_prefix (root : Origin) (v : String) (s : Hop) (n : Nat) (rs : List PiRedirect.Reply)
    (auth : s.auth = some v) (home : s.target.origin = root) :
    disclosed (hops s n rs) =
      ((hops s n rs).takeWhile (fun h => h.target.origin == root)).map (fun h => (h.target,v)) := by
  induction n generalizing s rs with
  | zero => simp [hops,disclosed,auth,home]
  | succ n ih =>
    cases rs with
    | nil => simp [hops,disclosed,auth,home]
    | cons r rest =>
      cases step : follow s r with
      | none => simp [hops,step,disclosed,auth,home]
      | some q =>
        have tail : hops s (n+1) (r :: rest) = s :: hops q n rest := by simp [hops,step]
        rw [tail]
        have cons : disclosed (s :: hops q n rest) = (s.target,v) :: disclosed (hops q n rest) := by
          simp [disclosed,auth]
        simp [cons,home]
        rcases r with ⟨status,next⟩
        cases next with
        | none => simp [follow] at step
        | some dst =>
          by_cases redirect : Pure.piRedirectStatus status <;> simp [follow,redirect] at step
          subst q
          by_cases same : s.target.origin = dst.origin
          · apply ih
            · simp [same,auth]
            · exact same.symm.trans home
          · rw [empty_disclosure _ _ _ (by simp [same])]
            have away : dst.origin ≠ root := fun h => same (home.trans h.symm)
            cases n <;> cases rest <;> simp [hops,away]

/-- Once the initial URL, method, body and admitted replies are fixed,
    rotating the normalized token changes no destination, method or body. -/
theorem rotation_preserves_public_hops (op : Operation) (dst : Target) (a b : String)
    (limit : Nat) (rs : List PiRedirect.Reply) :
    (hops (seed op dst a) limit rs).map eraseAuth = (hops (seed op dst b) limit rs).map eraseAuth := by
  rw [redirected_public_trace,redirected_public_trace]
  cases op <;> rfl

def outside (home : Origin) (hs : List Hop) := hs.filter (fun h => h.target.origin != home)

private theorem outside_erased (home : Origin) (hs : List Hop)
    (safe : ∀ h ∈ hs, h.target.origin ≠ home → h.auth = none) :
    outside home hs = outside home (hs.map eraseAuth) := by
  induction hs with
  | nil => rfl
  | cons h rest ih =>
    have tail := ih (fun x mem => safe x (List.mem_cons_of_mem _ mem))
    have head : (eraseAuth h).target = h.target := rfl
    by_cases atHome : h.target.origin = home
    · simpa [outside,head,atHome] using tail
    · have no := safe h (by simp) atHome
      have unchanged : eraseAuth h = h := by cases h; simp_all [eraseAuth]
      simpa [outside,unchanged,atHome] using tail

/-- Equality of the complete modeled observations at all outside origins,
    including the actual Authorization field at those dispatches. -/
theorem outside_observations_independent (op : Operation) (dst : Target) (a b : String)
    (limit : Nat) (rs : List PiRedirect.Reply) :
    outside dst.origin (hops (seed op dst a) limit rs) =
      outside dst.origin (hops (seed op dst b) limit rs) := by
  have clear (v : String) (h : Hop) (mem : h ∈ hops (seed op dst v) limit rs)
      (away : h.target.origin ≠ dst.origin) : h.auth = none := by
    have start : within dst.origin v (seed op dst v) := by cases op <;> simp [within,seed]
    cases eq : h.auth with
    | none => rfl
    | some k => exact (away ((all_hops_bound _ _ _ _ _ start h mem k eq).1)).elim
  rw [outside_erased _ _ (clear a),outside_erased _ (hops (seed op dst b) limit rs) (clear b),
    rotation_preserves_public_hops op dst a b]

private theorem at_dispatch (parts : String → Option Target) (op : Operation) (result : Option Send)
    (rs : List PiRedirect.Reply) (q : Hop) (v : String)
    (member : q ∈ dispatches parts op result rs) (auth : q.auth = some v) :
    ∃ s dst, result = some s ∧ parts s.destination = some dst ∧
      q.target.origin = dst.origin ∧ v = s.authorization := by
  cases e : result with
  | none => simp [dispatches,e] at member
  | some s =>
    cases d : parts s.destination with
    | none => simp [dispatches,e,d] at member
    | some dst =>
      have seen : q ∈ hops (seed op dst s.authorization) Pure.piRedirectLimit.toNat rs := by
        simpa [dispatches,e,d] using member
      have safe : within dst.origin s.authorization (seed op dst s.authorization) := by
        cases op <;> simp [within,seed]
      have bound := all_hops_bound _ _ _ _ _ safe q seen v auth
      exact ⟨s,dst,rfl,d,bound⟩

/-- A registry-backed MCP request, including an SSE reconnect with a new
    registry read. All redirects inside this one Fetch use the same read. -/
theorem registry_hop_origin (trusted : Bool) (global project : List Row) (name : String)
    (parse : String → Option String) (parts : String → Option Target) (getAuth : String → RegistryReply)
    (cancel : Bool) (body : Option String) (rs : List PiRedirect.Reply) (q : Hop) (v : String)
    (member : q ∈ dispatches parts (body.elim .getStream Operation.post)
      (registryRequest (load trusted global project) name parse getAuth cancel) rs)
    (auth : q.auth = some v) :
    ∃ row route href dst key headers, row ∈ global ∧ row.name = name ∧ row.value.route = some route ∧
      binding (global.foldl (step false) empty) name = some route ∧ parse route.url = some href ∧
      parts href = some dst ∧ q.target.origin = dst.origin ∧
      getAuth route.provider = .found (some key) headers ∧ key.isEmpty = false ∧
      FilesTransport.headerValue (Pure.mcBearer key) = some v ∧ cancel = false := by
  obtain ⟨s,dst,send,parsed,home,rfl⟩ := at_dispatch _ _ _ _ _ _ member auth
  obtain ⟨row,route,key,headers,mem,n,_,origin,base,owner,url,read,nonempty,val,live⟩ :=
    registry_request_origin _ _ _ _ _ _ _ _ send
  exact ⟨row,route,s.destination,dst,key,headers,mem,n,origin,base,url,parsed,home,owner ▸ read,nonempty,val,live⟩

theorem close_hop_origin (trusted : Bool) (global project : List Row) (name : String) (route : Route)
    (selected : activeRoute (load trusted global project) name = some route)
    (parse : String → Option String) (parts : String → Option Target) (started closed : Bool)
    (sid : Option String) (samples : List RegistryReply) (rs : List PiRedirect.Reply) (q : Hop) (v : String)
    (member : q ∈ dispatches parts .close (closing route parse started closed sid samples) rs)
    (auth : q.auth = some v) :
    ∃ row href dst pre key headers, row ∈ global ∧ row.name = name ∧ row.value.route = some route ∧
      parse route.url = some href ∧ parts href = some dst ∧ q.target.origin = dst.origin ∧
      samples = pre ++ [.found (some key) headers] ∧
      FilesTransport.headerValue (Pure.mcBearer key) = some v := by
  obtain ⟨s,dst,send,parsed,home,rfl⟩ := at_dispatch _ _ _ _ _ _ member auth
  obtain ⟨row,pre,key,headers,mem,n,_,origin,latest,_,url,val⟩ := file_close_origin _ _ _ _ _ selected _ _ _ _ _ _ send
  exact ⟨row,s.destination,dst,pre,key,headers,mem,n,origin,url,parsed,home,latest,val⟩

private theorem same_outside (op : Operation) (parts : String → Option Target) (a b : Send)
    (dst : Target) (rs : List PiRedirect.Reply) (same : a.destination = b.destination)
    (start : parts a.destination = some dst) :
    outside dst.origin (dispatches parts op (some a) rs) =
      outside dst.origin (dispatches parts op (some b) rs) := by
  have other : parts b.destination = some dst := same ▸ start
  simpa [dispatches,start,other] using
    outside_observations_independent op dst a.authorization b.authorization Pure.piRedirectLimit.toNat rs

theorem registry_outside_independent (trusted : Bool) (global project : List Row) (name : String)
    (parse : String → Option String) (parts : String → Option Target) (f g : String → RegistryReply)
    (body : Option String) (rs : List PiRedirect.Reply) (a b : Send) (dst : Target)
    (first : registryRequest (load trusted global project) name parse f false = some a)
    (second : registryRequest (load trusted global project) name parse g false = some b)
    (start : parts a.destination = some dst) :
    outside dst.origin (dispatches parts (body.elim .getStream Operation.post) (some a) rs) =
      outside dst.origin (dispatches parts (body.elim .getStream Operation.post) (some b) rs) := by
  obtain ⟨_,r,_,_,_,_,_,_,bound,_,url,_⟩ := registry_request_origin _ _ _ _ _ _ _ _ first
  obtain ⟨_,r',_,_,_,_,_,_,bound',_,url',_⟩ := registry_request_origin _ _ _ _ _ _ _ _ second
  have targets := Option.some.inj (bound.symm.trans bound')
  subst r'
  exact same_outside _ _ _ _ _ _ (Option.some.inj (url.symm.trans url')) start

theorem close_outside_independent (trusted : Bool) (global project : List Row) (name : String) (r : Route)
    (selected : activeRoute (load trusted global project) name = some r)
    (parse : String → Option String) (parts : String → Option Target) (sid : Option String)
    (xs ys : List RegistryReply) (rs : List PiRedirect.Reply) (a b : Send) (dst : Target)
    (first : closing r parse true false sid xs = some a)
    (second : closing r parse true false sid ys = some b) (start : parts a.destination = some dst) :
    outside dst.origin (dispatches parts .close (some a) rs) =
      outside dst.origin (dispatches parts .close (some b) rs) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,url,_⟩ := file_close_origin _ _ _ _ _ selected _ _ _ _ _ _ first
  obtain ⟨_,_,_,_,_,_,_,_,_,_,url',_⟩ := file_close_origin _ _ _ _ _ selected _ _ _ _ _ _ second
  exact same_outside _ _ _ _ _ _ (Option.some.inj (url.symm.trans url')) start

end HarnessSecurity.PiMcpRedirect
