import «HostAdmissionProgram.types»
import HostStatus

namespace HarnessSecurity.HostAdmission
open Pure

/-- Object token for a particular Peer instance. Distinct instances can carry
the same principal kind or public labels. -/
abbrev Peer := Nat

structure Lifetime where
  disposed : Bool := false
  ownerGone : Bool := false
  aborted : Bool := false
  destroyed : Bool := false
  deriving Repr

def stopped (l : Lifetime) := hostUnavailable l.disposed l.ownerGone l.aborted l.destroyed

inductive Verification
  | absent | failed | returned (peer : Peer) (aborted : Bool)
  deriving Repr, DecidableEq

/-- Each position denotes one registration in the initial snapshot. The
callback can change registration and request liveness before it returns. -/
structure Frame where
  presentBefore : Bool
  verification : Verification
  after : Lifetime
  presentAfter : Bool
  deriving Repr

inductive Decision | accepted (peer : Peer) | rejected (status : Nat) deriving DecidableEq, Repr

def decision (f : Frame) : Option Decision :=
  if !f.presentBefore then none
  else if stopped f.after then some (.rejected HostStatus.stopped)
  else match f.verification with
    | .returned p dead => if hostAccept f.presentAfter true dead then some (.accepted p) else none
    | _ => none

def threw (f : Frame) := f.presentBefore && (f.verification == .failed)

def scan (failed : Bool) : List Frame → Decision
  | [] => .rejected (if failed then HostStatus.verifierError else HostStatus.empty)
  | f :: rest => match decision f with
    | some d => d
    | none => scan (failed || threw f) rest

def registry (initial : Lifetime) (fs : List Frame) :=
  if stopped initial then Decision.rejected HostStatus.stopped else scan false fs

def verified (f : Frame) (p : Peer) : Prop :=
  f.presentBefore = true ∧ stopped f.after = false ∧ f.presentAfter = true ∧
    f.verification = .returned p false

private theorem chosen_iff (f : Frame) (p : Peer) :
    decision f = some (.accepted p) ↔ verified f p := by
  obtain ⟨before,result,after,registered⟩ := f
  cases before <;> cases h : stopped after <;> cases registered <;> cases result <;>
    simp [decision,verified,hostAccept,h]
  all_goals rename_i dead; cases dead <;> simp

private theorem scan_iff (fs : List Frame) (p : Peer) (errorSeen : Bool) :
    scan errorSeen fs = .accepted p ↔
    ∃ prior f later, fs = prior ++ f :: later ∧ (∀ x ∈ prior, decision x = none) ∧ verified f p := by
  induction fs generalizing errorSeen with
  | nil => simp [scan]
  | cons x xs ih =>
    constructor
    · intro h
      cases d : decision x with
      | none =>
        obtain ⟨prev,f,tail,eq,skip,ok⟩ := (ih _).mp (by simpa [scan,d] using h)
        exact ⟨x :: prev,f,tail,by simp [eq],by simpa [d] using skip,ok⟩
      | some r =>
        have win : r = .accepted p := by simpa [scan,d] using h
        exact ⟨[],x,xs,rfl,by simp,(chosen_iff _ _).mp (d.trans (congrArg some win))⟩
    · rintro ⟨prior,f,later,eq,skip,ok⟩
      cases prior with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        simp [scan,(chosen_iff _ _).mpr ok]
      | cons y ys =>
        simp only [List.cons_append,List.cons.injEq] at eq
        obtain ⟨rfl,tail⟩ := eq
        have d := skip x (by simp)
        simp only [scan,d]
        exact (ih _).mpr ⟨ys,f,later,tail,fun z hz => skip z (by simp [hz]),ok⟩

theorem registry_identity (initial : Lifetime) (fs : List Frame) (p : Peer) :
    registry initial fs = .accepted p ↔ stopped initial = false ∧
      ∃ prior f later, fs = prior ++ f :: later ∧ (∀ x ∈ prior, decision x = none) ∧ verified f p := by
  cases h : stopped initial <;> simp [registry,h,scan_iff]

theorem exhaustion_status (fs : List Frame) (failed : Bool) (empty : ∀ f ∈ fs, decision f = none) :
    scan failed fs = .rejected (if failed || fs.any threw then HostStatus.verifierError else HostStatus.empty) := by
  induction fs generalizing failed with
  | nil => simp [scan]
  | cons f fs ih =>
    have d := empty f (by simp)
    rw [scan,d]
    rw [ih _ (fun x hx => empty x (by simp [hx]))]
    simp [Bool.or_assoc]

inductive Web | allow (peer : Option Peer) | deny (status : Nat) deriving DecidableEq, Repr

/-- Default web transport has registered its source-policy hook. Anonymous
routes return without consulting a verifier. A required route observes peer
liveness again after the registry check. -/
def authorize (policy : String) (trusted : Bool) (initial : Lifetime) (fs : List Frame)
    (abortedAtHost : Peer → Bool) : Web :=
  if hostDeny policy then .deny HostStatus.denied else
  let admission : Web := if !trusted then .deny HostStatus.untrusted else
    if hostAnon policy then .allow none else match registry initial fs with
      | .accepted p => .allow (some p)
      | .rejected status => .deny status
  match admission with
  | .allow none => if hostPeerRequired policy true then .deny HostStatus.required else .allow none
  | .allow (some p) => if abortedAtHost p then .deny HostStatus.deadPeer else .allow (some p)
  | d => d

theorem required_exact (trusted : Bool) (initial : Lifetime) (fs : List Frame) (dead : Peer → Bool) (p : Peer) :
    authorize "required" trusted initial fs dead = .allow (some p) ↔
    trusted = true ∧ stopped initial = false ∧ dead p = false ∧
      ∃ prior f later, fs = prior ++ f :: later ∧ (∀ x ∈ prior, decision x = none) ∧ verified f p := by
  have bridge : authorize "required" trusted initial fs dead = .allow (some p) ↔
      trusted = true ∧ registry initial fs = .accepted p ∧ dead p = false := by
    cases trusted <;> cases h : registry initial fs with
    | rejected status => simp [authorize,hostDeny,hostAnon,h]
    | accepted q =>
      cases dk : dead q <;> simp [authorize,hostDeny,hostAnon,h,dk] <;> grind
  rw [bridge,registry_identity]
  tauto

theorem anonymous_has_no_principal (trusted : Bool) (initial : Lifetime) (fs : List Frame) (dead : Peer → Bool) :
    authorize "anonymous" trusted initial fs dead = if trusted then .allow none else .deny HostStatus.untrusted := by
  cases trusted <;> rfl

/-- isAuthenticated and authenticateApi are distinct reads of the request.
The API lookup is against the live operator map, by signed operator ID. -/
def tokenPeer (browserOK : Bool) (browser : Peer) (apiId : Option String) (operators : String → Option Peer) :=
  if browserOK then some browser else apiId.bind operators

theorem token_identity (browserOK : Bool) (browser : Peer) (apiId : Option String)
    (operators : String → Option Peer) (p : Peer) :
    tokenPeer browserOK browser apiId operators = some p ↔
    (browserOK = true ∧ p = browser) ∨
    (browserOK = false ∧ ∃ id, apiId = some id ∧ operators id = some p) := by
  cases browserOK <;> cases apiId <;> simp [tokenPeer,eq_comm]

inductive Credential | browser | api (operatorId : String) deriving DecidableEq, Repr

structure Claims where
  credential : Credential
  authority : String
  issued : Int
  expires : Int
  deriving DecidableEq, Repr

/-- Successful envelope and JSON shape parsing supplies claims. The MAC
comparison is with the HMAC of the actual encoded body under the host key.
Numeric inputs cover exact JS integer arithmetic on the represented path. -/
structure CookieRead where
  audience : Option String
  claims : Option Claims
  selected : Bool
  actualLength : Int
  expectedLength : Int
  equalBytes : Bool
  now : Int
  maxAge : Int
  deriving Repr

def readCookie (r : CookieRead) : Option Claims := do
  let a ← r.audience
  if !r.selected || hostBadMac r.actualLength r.expectedLength r.equalBytes then none else
    let c ← r.claims
    if c.credential == .api "" || c.authority != a || hostBadTime c.issued c.expires r.now r.maxAge then none
    else some c

def valid (r : CookieRead) (c : Claims) : Prop :=
  r.audience = some c.authority ∧ r.selected = true ∧ r.actualLength = r.expectedLength ∧
  r.equalBytes = true ∧ r.claims = some c ∧ c.credential ≠ .api "" ∧
  c.issued ≤ r.now ∧ r.now < c.expires ∧ c.issued < c.expires ∧ c.expires - c.issued ≤ r.maxAge

theorem cookie_exact (r : CookieRead) (c : Claims) : readCookie r = some c ↔ valid r c := by
  cases ha : r.audience <;> cases hc : r.claims <;>
    simp [readCookie,valid,ha,hc,hostBadMac,hostBadTime]
  grind

def cookiesSelect (b a : CookieRead) (browser : Peer) (operators : String → Option Peer) :=
  tokenPeer (((readCookie b).map Claims.credential) == some .browser) browser
    ((readCookie a).bind fun c => match c.credential with | .api id => some id | .browser => none) operators

theorem credential_provenance (b a : CookieRead) (browser p : Peer) (operators : String → Option Peer) :
    cookiesSelect b a browser operators = some p ↔
    ((∃ c, valid b c ∧ c.credential = .browser) ∧ p = browser) ∨
    ((¬ ∃ c, valid b c ∧ c.credential = .browser) ∧
      ∃ c id, valid a c ∧ c.credential = .api id ∧ operators id = some p) := by
  simp only [← cookie_exact]
  cases hb : readCookie b with
  | none =>
    cases ha : readCookie a with
    | none => simp [cookiesSelect,tokenPeer,hb,ha]
    | some ca => cases ck : ca.credential <;> simp [cookiesSelect,tokenPeer,hb,ha,ck]
  | some cb =>
    cases kb : cb.credential with
    | browser => simp [cookiesSelect,tokenPeer,hb,kb,eq_comm]
    | api bid =>
      cases ha : readCookie a with
      | none => simp [cookiesSelect,tokenPeer,hb,ha,kb]
      | some ca => cases ck : ca.credential <;> simp [cookiesSelect,tokenPeer,hb,ha,kb,ck]

def tokenFrame (chosen : Option Peer) (before after : Bool) (life : Lifetime) (dead : Peer → Bool) : Frame :=
  ⟨before, chosen.elim .absent (fun p => .returned p (dead p)),life,after⟩

theorem default_required_identity (trusted before after : Bool) (initial post : Lifetime)
    (b a : CookieRead) (browser p : Peer) (ops : String → Option Peer) (peerDead hostDead : Peer → Bool) :
    authorize "required" trusted initial [tokenFrame (cookiesSelect b a browser ops) before after post peerDead] hostDead =
      .allow (some p) ↔
    trusted = true ∧ stopped initial = false ∧ before = true ∧ stopped post = false ∧ after = true ∧
      peerDead p = false ∧ hostDead p = false ∧ cookiesSelect b a browser ops = some p := by
  cases h : cookiesSelect b a browser ops <;>
    simp [authorize,registry,scan,decision,tokenFrame,hostDeny,hostAnon,hostAccept]
  all_goals split_ifs <;> simp_all <;> grind

/-- Sample at invocation of either the resource responder or the HTTP handler.
A missing responder, post-authorization disconnect, or refusal delivers no Peer. -/
def delivery (existsRoute aborted destroyed : Bool) (answer : Web) : Option (Option Peer) :=
  if !existsRoute || hostCarrierGone aborted destroyed then none else match answer with
    | .allow p => some p
    | .deny _ => none

private theorem delivered_iff (existsRoute aborted destroyed : Bool) (answer : Web) (p : Peer) :
    delivery existsRoute aborted destroyed answer = some (some p) ↔
    existsRoute = true ∧ aborted = false ∧ destroyed = false ∧ answer = .allow (some p) := by
  cases existsRoute <;> cases aborted <;> cases destroyed <;> cases answer <;> simp [delivery,hostCarrierGone]

theorem responder_identity (existsRoute aborted destroyed trusted : Bool) (initial : Lifetime)
    (fs : List Frame) (dead : Peer → Bool) (p : Peer) :
    delivery existsRoute aborted destroyed (authorize "required" trusted initial fs dead) = some (some p) ↔
    existsRoute = true ∧ aborted = false ∧ destroyed = false ∧ trusted = true ∧ stopped initial = false ∧
      dead p = false ∧ ∃ prior f later, fs = prior ++ f :: later ∧
        (∀ x ∈ prior, decision x = none) ∧ verified f p := by
  rw [delivered_iff,required_exact]

theorem default_http_credential (existsRoute aborted destroyed trusted before after : Bool) (initial post : Lifetime)
    (browserRead apiRead : CookieRead) (browser p : Peer) (ops : String → Option Peer) (peerDead hostDead : Peer → Bool) :
    delivery existsRoute aborted destroyed (authorize "required" trusted initial
      [tokenFrame (cookiesSelect browserRead apiRead browser ops) before after post peerDead] hostDead) = some (some p) ↔
    existsRoute = true ∧ aborted = false ∧ destroyed = false ∧ trusted = true ∧ stopped initial = false ∧
    before = true ∧ stopped post = false ∧ after = true ∧ peerDead p = false ∧ hostDead p = false ∧
    (((∃ c, valid browserRead c ∧ c.credential = .browser) ∧ p = browser) ∨
      ((¬ ∃ c, valid browserRead c ∧ c.credential = .browser) ∧
        ∃ c id, valid apiRead c ∧ c.credential = .api id ∧ ops id = some p)) := by
  rw [delivered_iff,default_required_identity,credential_provenance]

end HarnessSecurity.HostAdmission
