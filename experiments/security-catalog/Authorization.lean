import Proofs
import Lean.Data.Json

namespace HarnessSecurity.Authorization
open Lean

structure Url where
  origin : String
  username : String := ""
  password : String := ""
  hostname : String := ""
  deriving DecidableEq, Repr

inductive Destination | absolute (url : String) | path (suffix : String)
structure Request where
  destination : Destination
  billing : String
  routeKind : String
  accepts : Array String
  headers : List String := ["authorization"]

structure Connection where
  base : String
  reference : String
  deriving DecidableEq, Repr

structure Bound where
  kind : String
  endpoint : String
  deployment : String
  reference : String
  deriving DecidableEq, Repr

inductive Candidate | unresolved (kind : String) | bound (target : Bound)
  deriving DecidableEq, Repr

/-- parse is the WHATWG URL constructor. Connection selection is observed after
the request override, registered connection and built-in fallback have run. -/
def bind (parse : String → Option Url) (dst : Destination) (kind : String) (conn : Option Connection) : Option Candidate := do
  let some c := conn | return .unresolved kind
  let some base := parse c.base | return .unresolved kind
  match dst with
  | .path suffix => return .bound ⟨kind,base.origin ++ suffix,base.origin,c.reference⟩
  | .absolute raw =>
    let some target := parse raw | return .unresolved kind
    if Pure.dshRefuseDestination target.origin base.origin target.username target.password then none
    else return .bound ⟨kind,raw,base.origin,c.reference⟩

def candidates (parse : String → Option Url) (connect : String → Option Connection) (r : Request) :=
  (Pure.dshAcceptedKinds (Pure.authBillingOrder r.billing r.routeKind) r.accepts).toList.filterMap
    (fun k => bind parse r.destination k (connect k))

inductive Reply (α : Type) | absent | failed (code : String) | grant (value : α)
  deriving DecidableEq, Repr

structure GrantData where
  token : String
  issuer : Url

structure Account where
  available : Bool
  closed : Bool
  removing : Bool
  inference : String
  platform : String
  record : Reply GrantData

structure Stores where
  -- On a key read, the payload has already undergone JavaScript String.trim.
  key : String → Reply String
  account : Account
  cancelled : String → Bool

abbrev Headers := List (String × String)
structure Issued where
  target : Bound
  headers : Headers
  deriving DecidableEq, Repr

structure Attempt where
  reads : List (String × String) := []
  outcome : Reply Issued := .absent
  deriving DecidableEq, Repr

private def accountRead (acc : Account) (b : Bound) : Reply Issued := match acc.record with
  | .failed e => .failed e
  | .absent => .absent
  | .grant g =>
    if g.token.startsWith Pure.authMockPrefix || Pure.authIssuerDenied acc.inference g.issuer.hostname g.issuer.origin acc.platform
    then .absent else .grant ⟨b,[(Pure.authAccountHeader,g.token)]⟩

def validKey (s : String) := !s.isEmpty && s.toList.all (fun c => 33 ≤ c.toNat && c.toNat ≤ 126)

private def keyRead (names : List String) (raw : Reply String) (b : Bound) : Reply Issued :=
  match raw with
  | .absent => .absent
  | .failed e => .failed e
  | .grant key =>
    if validKey key then .grant ⟨b,names.eraseDups.map (fun n => (n,Pure.authKeyHeader n key))⟩
    else .failed "INVALID_CREDENTIAL"

def resolve (parse : String → Option Url) (r : Request) (s : Stores) : Candidate → Attempt
  | .unresolved _ => ⟨[],.failed "UNRESOLVED_CONNECTION"⟩
  | .bound b =>
    if s.cancelled b.kind then ⟨[],.failed "ABORTED"⟩ else
    if b.kind = "api-key" then ⟨[("api-key",b.reference)], keyRead r.headers (s.key b.reference) b⟩ else
      let a := s.account
      if !a.available || Pure.authAccountClosed a.closed a.removing then {} else
      match parse b.endpoint with
      | none => ⟨[],.failed "INVALID_URL"⟩
      | some u =>
        if Pure.dshRefuseDestination u.origin a.inference u.username u.password then {} else
        ⟨[("account",b.endpoint)], accountRead a b⟩

/-- All connection candidates are constructed before lazy credential reads. -/
def choose (f : Candidate → Attempt) : List Candidate → Attempt
  | [] => {}
  | c::cs =>
    let a := f c
    match a.outcome with
    | .absent => let rest := choose f cs; ⟨a.reads ++ rest.reads,rest.outcome⟩
    | _ => a

def authorize (parse : String → Option Url) (connect : String → Option Connection) (r : Request) (s : Stores) :=
  choose (resolve parse r s) (candidates parse connect r)

theorem stop_at_first (f : Candidate → Attempt) (before : List Candidate) (c : Candidate) (after : List Candidate)
    (miss : ∀ x ∈ before, (f x).outcome = .absent) (found : (f c).outcome ≠ .absent) :
    choose f (before ++ c::after) = ⟨before.flatMap (fun x => (f x).reads) ++ (f c).reads,(f c).outcome⟩ := by
  induction before with
  | nil => cases hc : f c with | mk reads outcome => cases outcome <;> simp_all [choose]
  | cons x xs ih =>
    have hx := miss x (by simp)
    have tail := ih (fun y hy => miss y (by simp [hy]))
    simp [choose,hx,tail,List.append_assoc]

private theorem chosen_from (f : Candidate → Attempt) (cs : List Candidate) (g : Issued)
    (h : (choose f cs).outcome = .grant g) : ∃ c ∈ cs, (f c).outcome = .grant g := by
  induction cs with
  | nil => simp [choose] at h
  | cons c cs ih =>
    cases hc : (f c).outcome with
    | absent => obtain ⟨x,mem,ok⟩ := ih (by simpa [choose,hc] using h); exact ⟨x,by simp [mem],ok⟩
    | failed e => simp [choose,hc] at h
    | grant x => exact ⟨c,by simp,by simpa [choose,hc] using h⟩

private theorem from_binding (parse : String → Option Url) (r : Request) (s : Stores) (c : Candidate) (g : Issued)
    (ok : (resolve parse r s c).outcome = .grant g) : c = .bound g.target := by
  cases c with
  | unresolved k => simp [resolve] at ok
  | bound b =>
    simp only [resolve] at ok
    split at ok <;> try contradiction
    split at ok
    · cases k : s.key b.reference <;> simp [keyRead,k] at ok
      split at ok <;> simp_all
      exact congrArg Issued.target ok
    · split at ok <;> try contradiction
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      cases v : s.account.record <;> simp [accountRead,v] at ok
      split at ok <;> simp_all
      exact congrArg Issued.target ok


/-- A successful public authorize call returns the exact result of resolving
one of the bindings constructed from the accepted credential kinds. -/
theorem issued_binding (parse : String → Option Url) (connect : String → Option Connection)
    (r : Request) (s : Stores) (g : Issued) (hit : (authorize parse connect r s).outcome = .grant g) :
    ∃ k, k ∈ r.accepts.toList ∧ bind parse r.destination k (connect k) = some (.bound g.target) ∧
      (resolve parse r s (.bound g.target)).outcome = .grant g := by
  obtain ⟨candidate,mem,issued⟩ := chosen_from _ _ _ hit
  have eq := from_binding _ _ _ _ _ issued
  rw [eq] at mem issued
  obtain ⟨k,allowed,bound⟩ := List.mem_filterMap.mp mem
  simp [Pure.dshAcceptedKinds] at allowed
  exact ⟨k,by simpa using allowed.2,bound,issued⟩

theorem absolute_release (parse : String → Option Url) (connect : String → Option Connection) (r : Request)
    (s : Stores) (raw : String) (dst : r.destination = .absolute raw) (g : Issued)
    (ok : (authorize parse connect r s).outcome = .grant g) :
    g.target.kind ∈ (Pure.authBillingOrder r.billing r.routeKind).toList ∧
    g.target.kind ∈ r.accepts.toList ∧ g.target.endpoint = raw ∧
    ∃ c base u, connect g.target.kind = some c ∧ parse c.base = some base ∧ parse raw = some u ∧
      u.origin = base.origin ∧ g.target.deployment = base.origin ∧ u.username = "" ∧ u.password = "" := by
  obtain ⟨candidate,mem,h⟩ := chosen_from _ _ _ ok
  rw [from_binding _ _ _ _ _ h] at mem
  obtain ⟨k,allowed,binds⟩ := List.mem_filterMap.mp mem
  simp only [dst,bind] at binds
  cases con : connect k with
  | none => simp [con] at binds
  | some c =>
    cases bc : parse c.base with
    | none => simp [con,bc] at binds
    | some b =>
      cases rc : parse raw with
      | none => simp [con,bc,rc] at binds
      | some u =>
        by_cases mismatch : Pure.dshRefuseDestination u.origin b.origin u.username u.password = true
        · simp [con,bc,rc,mismatch] at binds
        · simp [con,bc,rc,mismatch] at binds
          simp [Pure.dshRefuseDestination] at mismatch
          simp [Pure.dshAcceptedKinds] at allowed
          rw [← binds]
          exact ⟨by simpa using allowed.1,by simpa using allowed.2,rfl,c,b,u,con,bc,rfl,mismatch.1,rfl,mismatch.2⟩

theorem path_release (parse : String → Option Url) (connect : String → Option Connection)
    (r : Request) (s : Stores) (path : String) (dst : r.destination = .path path) (g : Issued)
    (ok : (authorize parse connect r s).outcome = .grant g) :
    g.target.kind ∈ r.accepts.toList ∧ ∃ c u, connect g.target.kind = some c ∧ parse c.base = some u ∧
      g.target.endpoint = u.origin ++ path ∧ g.target.deployment = u.origin := by
  obtain ⟨candidate,mem,h⟩ := chosen_from _ _ _ ok
  rw [from_binding _ _ _ _ _ h] at mem
  obtain ⟨k,allowed,binds⟩ := List.mem_filterMap.mp mem
  simp only [dst,bind] at binds
  cases con : connect k with
  | none => simp [con] at binds
  | some c =>
    cases bc : parse c.base with
    | none => simp [con,bc] at binds
    | some u =>
      simp [con,bc] at binds
      simp [Pure.dshAcceptedKinds] at allowed
      rw [← binds]
      exact ⟨by simpa using allowed.2,c,u,con,bc,rfl,rfl⟩

theorem account_release (parse : String → Option Url) (r : Request) (s : Stores) (b : Bound)
    (kind : b.kind = "account") (g : Issued) (ok : (resolve parse r s (.bound b)).outcome = .grant g) :
    ∃ u grant, parse b.endpoint = some u ∧ u.origin = s.account.inference ∧ u.username = "" ∧ u.password = "" ∧
      s.account.record = .grant grant ∧ grant.token.startsWith Pure.authMockPrefix = false ∧
      Pure.authIssuerDenied s.account.inference grant.issuer.hostname grant.issuer.origin s.account.platform = false ∧
      g.headers = [(Pure.authAccountHeader,grant.token)] := by
  simp only [resolve,kind] at ok
  split at ok <;> try contradiction
  simp at ok
  split at ok <;> try contradiction
  cases parsed : parse b.endpoint with
  | none => simp [parsed] at ok
  | some u =>
    simp [parsed] at ok
    split at ok <;> try contradiction
    rename_i allowed
    cases read : s.account.record <;> simp [accountRead,read] at ok
    split at ok <;> simp_all [Pure.dshRefuseDestination]
    grind

private theorem read_from (f : Candidate → Attempt) (cs : List Candidate) (read : String × String)
    (observed : read ∈ (choose f cs).reads) : ∃ c ∈ cs, read ∈ (f c).reads := by
  induction cs with
  | nil => simp [choose] at observed
  | cons c cs ih =>
    cases h : (f c).outcome with
    | failed | grant => exact ⟨c,by simp,by simpa [choose,h] using observed⟩
    | absent =>
      simp [choose,h] at observed
      rcases observed with here | later
      · exact ⟨c,by simp,here⟩
      · obtain ⟨x,mem,ok⟩ := ih later; exact ⟨x,by simp [mem],ok⟩

/-- Even an unsuccessful lookup must first have passed that credential kind's
absolute destination guard. Unresolved and excluded candidates cannot read. -/
theorem reads_require_destination (parse : String → Option Url) (connect : String → Option Connection)
    (r : Request) (s : Stores) (raw : String) (dst : r.destination = .absolute raw) (read : String × String)
    (observed : read ∈ (authorize parse connect r s).reads) :
    ∃ k c base u, k ∈ r.accepts.toList ∧ connect k = some c ∧ parse c.base = some base ∧ parse raw = some u ∧
      u.origin = base.origin ∧ u.username = "" ∧ u.password = "" ∧
      read ∈ (resolve parse r s (.bound ⟨k,raw,base.origin,c.reference⟩)).reads := by
  obtain ⟨cand,mem,rd⟩ := read_from _ _ _ observed
  obtain ⟨k,allowed,bound⟩ := List.mem_filterMap.mp mem
  cases cand with
  | unresolved => simp [resolve] at rd
  | bound b =>
    simp only [dst,bind] at bound
    cases hc : connect k with
    | none => simp [hc] at bound
    | some c =>
      cases hb : parse c.base with
      | none => simp [hc,hb] at bound
      | some base =>
        cases hu : parse raw with
        | none => simp [hc,hb,hu] at bound
        | some u =>
          by_cases mismatch : Pure.dshRefuseDestination u.origin base.origin u.username u.password = true
          · simp [hc,hb,hu,mismatch] at bound
          · simp [hc,hb,hu,mismatch] at bound
            simp [Pure.dshRefuseDestination] at mismatch
            simp [Pure.dshAcceptedKinds] at allowed
            subst b
            exact ⟨k,c,base,u,by simpa using allowed.2,hc,hb,rfl,mismatch.1,mismatch.2.1,mismatch.2.2,rd⟩

/-- Observable result of the api-key branch. The abort flag is sampled
    before the asynchronous read of the selected reference. -/
theorem key_attempt (parse : String → Option Url) (r : Request) (s : Stores) (b : Bound)
    (kind : b.kind = "api-key") :
    resolve parse r s (.bound b) =
      if s.cancelled b.kind then ⟨[],.failed "ABORTED"⟩ else
      ⟨[("api-key",b.reference)],match s.key b.reference with
        | .absent => .absent
        | .failed e => .failed e
        | .grant k => if validKey k then .grant ⟨b,r.headers.eraseDups.map fun n => (n,Pure.authKeyHeader n k)⟩
                      else .failed "INVALID_CREDENTIAL"⟩ := by
  simp [resolve,kind,keyRead]

theorem key_header_scope (parse : String → Option Url) (r : Request) (s : Stores) (b : Bound)
    (kind : b.kind = "api-key") (g : Issued) (ok : (resolve parse r s (.bound b)).outcome = .grant g) :
    ∃ key, s.key b.reference = .grant key ∧ validKey key = true ∧
      g.headers = r.headers.eraseDups.map (fun n => (n,Pure.authKeyHeader n key)) := by
  simp only [resolve,kind] at ok
  split at ok <;> try contradiction
  simp at ok
  cases h : s.key b.reference <;> simp [keyRead,h] at ok
  split at ok <;> try contradiction
  simp_all
  exact congrArg Issued.headers ok.symm

/-- With no account grant on the selected provider, any successful authorization
    is backed by a valid independent key at the selected reference. -/
theorem absent_account_key_only (parse : String → Option Url) (connect : String → Option Connection)
    (r : Request) (s : Stores) (g : Issued) (absent : s.account.record = .absent)
    (hit : (authorize parse connect r s).outcome = .grant g) :
    g.target.kind = "api-key" ∧ ∃ key, s.key g.target.reference = .grant key ∧ validKey key = true ∧
      g.headers = r.headers.eraseDups.map (fun n => (n,Pure.authKeyHeader n key)) := by
  obtain ⟨_,_,_,resolved⟩ := issued_binding _ _ _ _ _ hit
  by_cases kind : g.target.kind = "api-key"
  · exact ⟨kind,key_header_scope _ _ _ _ kind _ resolved⟩
  · simp only [resolve,kind] at resolved
    split at resolved <;> try contradiction
    simp at resolved
    split at resolved <;> try contradiction
    split at resolved <;> try contradiction
    split at resolved <;> simp_all [accountRead]

end HarnessSecurity.Authorization
