import PiBodyValue
import PiMcpRedirect
import PiJSONNumber
import «PiMcpStoreProgram.types»

namespace HarnessSecurity.PiMcpOAuthStore
open PiBody

/-- URL.href is supplied by the host URL parser. The store compares the full
    serialized URL, including path and query, and the Pi MCP namespace. -/
structure Keys where
  current : String
  legacy : String
  deriving Repr, DecidableEq

def keys (name href : String) : Keys := ⟨Pure.msKey (name.replace "-" "_") href,href⟩

/-- Own fields after successful JSON parsing. Missing is Value.undef; stored
    JSON null is a present field. Records are observed as JSON values. -/
abbrev Disk := String → Value
def empty : Disk := fun _ => .undef
def set (d : Disk) (k : String) (v : Value) : Disk := fun q => if q = k then v else d q
def present : Value → Bool | .undef => false | _ => true

inductive Action where | load | tokens | save (v : Value) | remove
inductive Edit where
  | keep | put (key : String) (v : Value) | erase (key : String) | move (old dest : String) (v : Value)

def Edit.apply (e : Edit) (d : Disk) : Disk := match e with
  | .keep => d
  | .put k v => set d k v
  | .erase k => set d k .undef
  | .move old dest v => set (set d dest v) old .undef

def Edit.migration : Edit → Option String | .move old _ _ => some old | _ => none
def Edit.writes : Edit → Bool | .keep => false | _ => true

structure Tx where
  target : Keys
  action : Action

def plan (t : Tx) (d : Disk) : Value × Edit :=
  let k := t.target
  let own := d k.current
  let old := d k.legacy
  match t.action with
  | .load => if Pure.msKeep own.truth old.truth then (own,.keep) else (old,.move k.legacy k.current old)
  | .tokens => ((Value.coalesce own old).get "tokens",.keep)
  | .save v => (.undef,.put k.current v)
  | .remove => let which := Pure.msRemove (present own) (present old)
               if which = 1 then (.bool true,.erase k.current)
               else if which = 2 then (.bool true,.erase k.legacy)
               else (.bool false,.keep)

def next (t : Tx) (d : Disk) := (plan t d).2.apply d
def run (d : Disk) (ts : List Tx) := ts.foldl (fun state t => next t state) d
def owns (k : Keys) (q : String) : Prop := q = k.current ∨ q = k.legacy
def agree (k : Keys) (d e : Disk) : Prop := d k.current = e k.current ∧ d k.legacy = e k.legacy

theorem plan_local (t : Tx) (d e : Disk) (h : agree t.target d e) : plan t d = plan t e := by
  simp [plan,h.1,h.2]

theorem field_frame (t : Tx) (d : Disk) (q : String) (outside : ¬owns t.target q) :
    next t d q = d q := by
  have a : q ≠ t.target.current := fun h => outside (Or.inl h)
  have b : q ≠ t.target.legacy := fun h => outside (Or.inr h)
  rcases t with ⟨k,act⟩
  cases h : Pure.msKeep (d k.current).truth (d k.legacy).truth <;>
    cases x : present (d k.current) <;> cases y : present (d k.legacy) <;> cases act <;>
    simp_all [plan,next,Pure.msRemove,Edit.apply,set]

theorem history_frame (ts : List Tx) (d : Disk) (q : String) (skip : ∀ t ∈ ts, ¬owns t.target q) :
    run d ts q = d q := by
  induction ts generalizing d with
  | nil => rfl
  | cons t rest ih =>
    change run (next t d) rest q = d q
    rw [ih _ (fun a h => skip a (List.mem_cons_of_mem _ h)),field_frame _ _ _ (skip t (by simp))]

theorem histories_agree (k : Keys) (d e : Disk) (a b : List Tx) (initial : agree k d e)
    (left : ∀ x ∈ a, ∀ q, owns k q → ¬owns x.target q)
    (right : ∀ x ∈ b, ∀ q, owns k q → ¬owns x.target q) :
    agree k (run d a) (run e b) := by
  constructor
  · rw [history_frame _ _ _ (fun x h => left x h _ (Or.inl rfl)),
        history_frame _ _ _ (fun x h => right x h _ (Or.inl rfl))]
    exact initial.1
  · rw [history_frame _ _ _ (fun x h => left x h _ (Or.inr rfl)),
        history_frame _ _ _ (fun x h => right x h _ (Or.inr rfl))]
    exact initial.2

theorem isolated_observation (t : Tx) (d e : Disk) (a b : List Tx) (initial : agree t.target d e)
    (left : ∀ x ∈ a, ∀ k, owns t.target k → ¬owns x.target k)
    (right : ∀ x ∈ b, ∀ k, owns t.target k → ¬owns x.target k) :
    plan t (run d a) = plan t (run e b) := by
  exact plan_local _ _ _ (histories_agree _ _ _ _ _ initial left right)

theorem migrate_exact (k : Keys) (d : Disk) :
    (plan ⟨k,.load⟩ d).2.migration = some k.legacy ↔
      (d k.current).truth = false ∧ (d k.legacy).truth = true := by
  cases a : (d k.current).truth <;> cases b : (d k.legacy).truth <;> simp [plan,Pure.msKeep,Edit.migration,a,b]

theorem claim_effect (k : Keys) (d : Disk) (distinct : k.current ≠ k.legacy)
    (claim : (plan ⟨k,.load⟩ d).2.migration = some k.legacy) :
    (plan ⟨k,.load⟩ d).1 = d k.legacy ∧ next ⟨k,.load⟩ d k.current = d k.legacy ∧
      next ⟨k,.load⟩ d k.legacy = .undef := by
  obtain ⟨own,old⟩ := (migrate_exact ..).mp claim
  simp [plan,own,old,Pure.msKeep,next,Edit.apply,set,distinct]

theorem remove_priority (k : Keys) (d : Disk) (distinct : k.legacy ≠ k.current)
    (own : present (d k.current) = true) :
    (plan ⟨k,.remove⟩ d).1 = .bool true ∧ next ⟨k,.remove⟩ d k.current = .undef ∧
    next ⟨k,.remove⟩ d k.legacy = d k.legacy := by
  simp [next,plan,Pure.msRemove,own,Edit.apply,set,distinct]

theorem peek_without_migration (k : Keys) (d : Disk) :
    (plan ⟨k,.tokens⟩ d).1 = (Value.coalesce (d k.current) (d k.legacy)).get "tokens" ∧
    next ⟨k,.tokens⟩ d = d := ⟨rfl,rfl⟩

/-- Only successful serialized file operations are listed. No external writer
    creates a named entry under the legacy URL being tracked. -/
def claims (old : String) (d : Disk) : List Tx → Nat
  | [] => 0
  | t :: ts => (if (plan t d).2.migration = some old then 1 else 0) + claims old (next t d) ts

private theorem old_empty (old : String) (d : Disk) (t : Tx) (unwritten : t.target.current ≠ old)
    (absent : d old = .undef) :
    (plan t d).2.migration ≠ some old ∧ next t d old = .undef := by
  rcases t with ⟨k,act⟩
  have nc : old ≠ k.current := Ne.symm unwritten
  by_cases same : k.legacy = old
  · cases x : present (d k.current) <;> cases act <;>
      simp_all [plan,next,Pure.msKeep,Pure.msRemove,Edit.apply,Edit.migration,set,Value.truth,present]
  · have outside : ¬owns k old := by simp [owns,nc,Ne.symm same]
    refine ⟨?_,(field_frame ⟨k,act⟩ d old outside).trans absent⟩
    cases h : Pure.msKeep (d k.current).truth (d k.legacy).truth <;>
      cases x : present (d k.current) <;> cases y : present (d k.legacy) <;> cases act <;>
      simp_all [plan,Pure.msRemove,Edit.migration]

theorem absent_legacy_persists (old : String) (d : Disk) (ts : List Tx)
    (absent : d old = .undef) (named : ∀ t ∈ ts, t.target.current ≠ old) : run d ts old = .undef := by
  induction ts generalizing d with
  | nil => exact absent
  | cons t rest ih =>
    exact ih _ (old_empty old d t (named t (by simp)) absent).2 (fun x h => named x (List.mem_cons_of_mem _ h))

/-- With a retired URL-only record, other named accounts at the same URL
    may load, peek, save or remove between any two calls of this account. -/
structure Round where
  other : Bool → List Tx
  localAction : Action

def observeRounds (side : Bool) (k : Keys) (d : Disk) : List Round → List (Value × Bool)
  | [] => []
  | r :: rs =>
    let before := run d (r.other side)
    let tx : Tx := ⟨k,r.localAction⟩
    let (v,e) := plan tx before
    (v,e.writes) :: observeRounds side k (e.apply before) rs

private theorem same_field_after (edit : Edit) (d e : Disk) (q : String) (eq : d q = e q) :
    edit.apply d q = edit.apply e q := by cases edit <;> simp [Edit.apply,set,eq]

theorem next_agrees (t : Tx) (d e : Disk) (before : agree t.target d e) :
    agree t.target (next t d) (next t e) := by
  unfold next
  rw [plan_local t d e before]
  exact ⟨same_field_after _ _ _ _ before.1, same_field_after _ _ _ _ before.2⟩

theorem named_account_isolation (k : Keys) (d e : Disk) (schedule : List Round)
    (separate : k.current ≠ k.legacy) (own : d k.current = e k.current)
    (oldD : d k.legacy = .undef) (oldE : e k.legacy = .undef)
    (foreign : ∀ r ∈ schedule, ∀ side, ∀ t ∈ r.other side,
      ¬owns t.target k.current ∧ t.target.current ≠ k.legacy) :
    observeRounds false k d schedule = observeRounds true k e schedule := by
  induction schedule generalizing d e with
  | nil => rfl
  | cons r rs ih =>
    let tx : Tx := ⟨k,r.localAction⟩
    let a := run d (r.other false)
    let b := run e (r.other true)
    have safe := foreign r (by simp)
    have a0 : a k.legacy = .undef := absent_legacy_persists _ d _ oldD (fun t h => (safe false t h).2)
    have b0 : b k.legacy = .undef := absent_legacy_persists _ e _ oldE (fun t h => (safe true t h).2)
    have ab : a k.current = b k.current :=
      (history_frame _ d _ (fun t h => (safe false t h).1)).trans
        (own.trans (history_frame _ e _ (fun t h => (safe true t h).1)).symm)
    have same := plan_local tx a b ⟨ab,a0.trans b0.symm⟩
    have later : next tx a k.current = next tx b k.current := by
      unfold next
      rw [same]
      exact same_field_after _ _ _ _ ab
    have tail := ih (next tx a) (next tx b) later (old_empty _ a tx separate a0).2
      (old_empty _ b tx separate b0).2 (fun x h => foreign x (List.mem_cons_of_mem r h))
    change ((plan tx a).1,(plan tx a).2.writes) :: observeRounds false k (next tx a) rs =
      ((plan tx b).1,(plan tx b).2.writes) :: observeRounds true k (next tx b) rs
    rw [tail,same]

private theorem no_more_claims (old : String) (d : Disk) (ts : List Tx) (absent : d old = .undef)
    (fresh : ∀ t ∈ ts, t.target.current ≠ old) : claims old d ts = 0 := by
  induction ts generalizing d with
  | nil => rfl
  | cons t rest ih =>
    obtain ⟨no,still⟩ := old_empty old d t (fresh t (by simp)) absent
    simp [claims,no,ih _ still (fun x h => fresh x (List.mem_cons_of_mem _ h))]

theorem at_most_one_legacy_claim (old : String) (d : Disk) (ts : List Tx)
    (separate : ∀ t ∈ ts, t.target.current ≠ old) : claims old d ts ≤ 1 := by
  induction ts generalizing d with
  | nil => simp [claims]
  | cons t ts ih =>
    have tail := fun x (h : x ∈ ts) => separate x (List.mem_cons_of_mem t h)
    by_cases hit : (plan t d).2.migration = some old
    · have absent : next t d old = .undef := by
        cases h : (plan t d).2 <;> simp [h,Edit.migration] at hit
        simp [next,h,Edit.apply,set,hit]
      simp [claims,hit,no_more_claims old _ ts absent tail]
    · simpa [claims,hit] using ih (next t d) tail

/-- Every normalized HTTP(S) URL starts with h; every namespaced key starts
    with m. A save to any generated key cannot recreate that legacy slot. -/
theorem generated_key_separate (name href suffix : String) :
    (keys name href).current ≠ "h" ++ suffix := by
  intro h
  have clash := congrArg (fun s : String => s.toList.head?) h
  simp [keys,Pure.msKey,String.toList_append] at clash

theorem http_history_claim_bound (suffix : String) (d : Disk) (ops : List (String × String × Action)) :
    claims ("h" ++ suffix) d (ops.map fun (name,href,a) => ⟨keys name href,a⟩) ≤ 1 := by
  apply at_most_one_legacy_claim
  intro t ht
  obtain ⟨⟨n,url,a⟩,_,rfl⟩ := List.mem_map.mp ht
  exact generated_key_separate n url suffix

/-- The key that supplied the record returned by load, before any move. -/
def sourceKey (k : Keys) (d : Disk) :=
  if Pure.msKeep (d k.current).truth (d k.legacy).truth then k.current else k.legacy

theorem load_origin (k : Keys) (d : Disk) :
    (plan ⟨k,.load⟩ d).1 = d (sourceKey k d) := by
  cases h : Pure.msKeep (d k.current).truth (d k.legacy).truth <;> simp [sourceKey,plan,h]

def field (state : Value) (name : String) := (state.get "tokens").get name

/-- Use the existing binary64 rounding for parsed JSON numbers. The injected
    coercion only applies to a present expiry of a non-numeric JSON type. -/
def numeric (fallback : Value → Float) (v : Value) : Float :=
  match v with
  | .num n =>
    let mag := Float.ofBits (PiJSONNumber.nearestBits n.mantissa.natAbs (10^n.exponent)).toUInt64
    if n.mantissa < 0 then -mag else mag
  | x => fallback x

def direct (coerce : Value → Float) (now : Float) (state : Value) : Bool :=
  let stamp := state.get "tokensExpireAt"
  let expired := present stamp && decide (numeric coerce stamp - Float.ofInt Pure.msSkew ≤ now)
  Pure.msDirect expired (field state "refresh_token").truth

/-- Excludes a failed file read. The second snapshot is observed after refresh
    settles, even on refresh rejection; other serialized writers may intervene. -/
def chosen (k : Keys) (coerce : Value → Float) (now : Float) (first last : Option Disk) : Option Disk := do
  let d ← first
  if direct coerce now (plan ⟨k,.load⟩ d).1 then return d else last

def access (k : Keys) (coerce : Value → Float) (now : Float) (first last : Option Disk) : Value :=
  match chosen k coerce now first last with
  | none => .undef
  | some d => field (plan ⟨k,.load⟩ d).1 "access_token"

theorem read_again (k : Keys) (coerce : Value → Float) (now : Float) (d : Disk) (last : Option Disk)
    (retry : direct coerce now (plan ⟨k,.load⟩ d).1 = false) :
    chosen k coerce now (some d) last = last := by simp [chosen,retry]

theorem read_source (k : Keys) (coerce : Value → Float) (now : Float) (first last : Option Disk)
    (key : String) (ret : access k coerce now first last = .str key) :
    ∃ d, (first = some d ∨ last = some d) ∧
      field (d (sourceKey k d)) "access_token" = .str key := by
  cases f : first with
  | none => simp [access,chosen,f] at ret
  | some d =>
    cases path : direct coerce now (plan ⟨k,.load⟩ d).1
    · cases l : last with
      | none => simp [access,chosen,f,l,path] at ret
      | some v =>
        refine ⟨v,Or.inr rfl,?_⟩
        rw [← load_origin k v]
        simpa [access,chosen,f,l,path] using ret
    · refine ⟨d,Or.inl rfl,?_⟩
      rw [← load_origin k d]
      simpa [access,chosen,f,path] using ret

/-- The stock refresh callback re-reads while holding the lock. For typed
    OAuth data, access_token is a string or undefined. An exchange here
    denotes entry into refreshStoredTokens, before its network operations. -/
def tokenString : Value → Option String | .str s => some s | _ => none

def refreshDecision (k : Keys) (stale : Option String) (locked : Disk) :=
  let state := (plan ⟨k,.load⟩ locked).1
  Pure.msLockedAction (tokenString (field state "access_token") != stale) (field state "refresh_token").truth

theorem exchange_requires_matching_record (k : Keys) (stale : Option String) (locked : Disk) :
    refreshDecision k stale locked = 2 ↔
      tokenString (field (locked (sourceKey k locked)) "access_token") = stale ∧
      (field (locked (sourceKey k locked)) "refresh_token").truth = true := by
  unfold refreshDecision
  rw [load_origin]
  by_cases h : tokenString (field (locked (sourceKey k locked)) "access_token") = stale <;>
    cases x : (field (locked (sourceKey k locked)) "refresh_token").truth <;> simp [Pure.msLockedAction,h] <;> exact x

def proactiveExchange (k : Keys) (coerce : Value → Float) (now : Float) (initial : Disk) (locked : Option Disk) :=
  let before := (plan ⟨k,.load⟩ initial).1
  !direct coerce now before && locked.any (fun d => refreshDecision k (tokenString (field before "access_token")) d == 2)

theorem proactive_origin (k : Keys) (coerce : Value → Float) (now : Float) (initial : Disk) (locked : Option Disk) :
    proactiveExchange k coerce now initial locked = true ↔
      direct coerce now (initial (sourceKey k initial)) = false ∧
      ∃ d, locked = some d ∧
        tokenString (field (d (sourceKey k d)) "access_token") =
          tokenString (field (initial (sourceKey k initial)) "access_token") ∧
        (field (d (sourceKey k d)) "refresh_token").truth = true := by
  cases locked <;> simp [proactiveExchange,load_origin,exchange_requires_matching_record]

/-- A connection in stock MCP OAuth mode, with well-typed token fields.
    Parts is the Fetch URL decomposition. Other authentication modes and the
    initial request admission are outside this particular trace. -/
def oauthHops (name href : String) (parts : String → Option PiRedirect.Target) (coerce : Value → Float)
    (now : Float) (first last : Option Disk) (body : Option String) (rs : List PiRedirect.Reply) :=
  (do
    let dst ← parts href
    let .str key := access (keys name href) coerce now first last | none
    guard (!key.isEmpty)
    let header ← FilesTransport.headerValue (Pure.mcBearer key)
    return PiRedirect.hops (PiMcpRedirect.seed (body.elim .getStream PiMcpRedirect.Operation.post) dst header) Pure.piRedirectLimit.toNat rs).getD []

theorem oauth_hop_source (name href : String) (parts : String → Option PiRedirect.Target) (coerce : Value → Float)
    (now : Float) (first last : Option Disk) (body : Option String) (rs : List PiRedirect.Reply)
    (q : PiRedirect.Hop) (value : String)
    (mem : q ∈ oauthHops name href parts coerce now first last body rs) (auth : q.auth = some value) :
    ∃ d dst key, (first = some d ∨ last = some d) ∧ parts href = some dst ∧ q.target.origin = dst.origin ∧
      field (d (sourceKey (keys name href) d)) "access_token" = .str key ∧ key.isEmpty = false ∧
      FilesTransport.headerValue (Pure.mcBearer key) = some value := by
  cases dest : parts href <;> cases got : access (keys name href) coerce now first last <;>
    simp [oauthHops,dest,got,guard] at mem
  rename_i dst key
  by_cases blank : key = "" <;> cases norm : FilesTransport.headerValue (Pure.mcBearer key) <;> simp [blank,norm] at mem
  rename_i header
  obtain ⟨d,whenRead,source⟩ := read_source _ _ _ _ _ _ got
  have start : PiRedirect.within dst.origin header (PiMcpRedirect.seed (body.elim .getStream PiMcpRedirect.Operation.post) dst header) := by
    cases body <;> simp [PiRedirect.within,PiMcpRedirect.seed]
  obtain ⟨home,rfl⟩ := PiRedirect.all_hops_bound _ _ _ _ _ start q mem value auth
  exact ⟨d,dst,key,whenRead,rfl,home,source,by simpa using blank,norm⟩

end HarnessSecurity.PiMcpOAuthStore
