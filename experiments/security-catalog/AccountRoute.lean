import «AccountRouteProgram.types»

namespace HarnessSecurity.AccountRoute
open Pure

inductive Op | profile | balance | list | content | event | logout
  deriving DecidableEq, Repr

def Op.key : Op → String
  | .profile => "profile" | .balance => "balance" | .list => "list"
  | .content => "content" | .event => "event" | .logout => "logout"

def platform := "https://platform.deepseek.com"
def harness := "https://harness.deepseek.com"

def recipient : Op → String
  | .list | .content | .event => harness
  | _ => platform

structure Grant where
  issuer : String
  token : String

/-- Supplied to the API by the caller. encodedId is the encodeURIComponent
    result for id at the notification-content call site. -/
structure Arguments where
  id : String := ""
  encodedId : String := ""
  interaction : String := ""

structure PublicRequest where
  origin : String
  target : String
  verb : String
  body : Option (String × String)
  redirect : String
  deriving DecidableEq, Repr

structure Request where
  route : PublicRequest
  credential : String × String
  deriving DecidableEq, Repr

def build (op : Op) (a : Arguments) (token : String) : Request :=
  let suffix := acPath op.key ++ (if op = .content then a.encodedId else "")
  ⟨⟨acOrigin op.key,acOrigin op.key ++ suffix,acVerb op.key,
    if op = .event then some (a.id,a.interaction) else none,acRedirect⟩,(acHeader,token)⟩

/-- A one-key read of the provider's stored grant. valid is the result of Zod
    payload validation, and is distinct from record.kind and issuer matching. -/
structure Stored where
  kind : String
  valid : Bool
  grant : Grant

def selectGrant (record : Option Stored) : Option Grant := do
  let s ← record
  if s.kind ≠ "grant" || !s.valid || acIssuerMismatch s.grant.issuer platform then none else some s.grant

def send (op : Op) (a : Arguments) (record : Option Stored) (ready : Bool) : Option Request := do
  if !ready then none else
    let g ← selectGrant record
    return build op a g.token

theorem selection_iff (record : Option Stored) (g : Grant) : selectGrant record = some g ↔
    ∃ s, record = some s ∧ s.kind = "grant" ∧ s.valid = true ∧ s.grant.issuer = platform ∧ s.grant = g := by
  cases record <;> simp [selectGrant,acIssuerMismatch]
  all_goals grind

theorem dispatch_evidence (op : Op) (a : Arguments) (record : Option Stored) (ready : Bool) (r : Request)
    (fired : send op a record ready = some r) :
    ready = true ∧ ∃ s, record = some s ∧ s.kind = "grant" ∧ s.valid = true ∧
      s.grant.issuer = platform ∧ r = build op a s.grant.token := by
  cases ready with
  | false => simp [send] at fired
  | true =>
    cases sel : selectGrant record with
    | none => simp [send,sel] at fired
    | some g =>
      have eq : build op a g.token = r := by simpa [send,sel] using fired
      obtain ⟨s,recorded,k,v,origin,rfl⟩ := (selection_iff ..).mp sel
      exact ⟨rfl,s,recorded,k,v,origin,eq.symm⟩

theorem destination_and_header (op : Op) (a : Arguments) (token : String) :
    let r := build op a token
    r.route.origin = recipient op ∧ r.credential = ("x-dsh-auth-token",token) ∧
    r.route.redirect = "error" ∧ (r.route.body.isSome = true ↔ op = .event) := by
  cases op <;> simp [build,recipient,Op.key,acOrigin,acRedirect,acHeader,platform,harness]

theorem wrong_issuer_stops (op : Op) (a : Arguments) (s : Stored) (ready : Bool)
    (wrong : s.grant.issuer ≠ platform) : send op a (some s) ready = none := by
  cases ready <;> simp [send,selectGrant,acIssuerMismatch,wrong]

theorem same_public_request (op : Op) (a : Arguments) (t u : String) :
    (build op a t).route = (build op a u).route := rfl

structure Client where
  version : String
  wireLocale : String
  offsetSeconds : String

/-- Default local Web sets no deployment headers and uses a null desktop platform.
    Values are the JS strings immediately before native Headers normalization. -/
def headers (c : Client) (r : Request) : List (String × String) :=
  [("x-client-bundle-id",""),("x-client-platform","web"),("x-client-version",c.version),
    ("x-client-locale",c.wireLocale),("x-client-timezone-offset",c.offsetSeconds),r.credential] ++
  (if r.route.body.isSome then [("content-type","application/json")] else [])

theorem only_grant_header (c : Client) (op : Op) (a : Arguments) (token : String) :
    (headers c (build op a token)).filter (fun h => h.1 == "x-dsh-auth-token") = [("x-dsh-auth-token",token)] := by
  cases op <;> rfl

theorem other_headers_equal (c : Client) (op : Op) (a : Arguments) (left right : String) :
    (headers c (build op a left)).filter (fun h => h.1 != "x-dsh-auth-token") =
    (headers c (build op a right)).filter (fun h => h.1 != "x-dsh-auth-token") := by
  cases op <;> rfl

/-- Data read from response, including validation failures. Codes and issue
    locations come from the parsed server response, never from init.headers. -/
inductive Payload
  | malformedJson | schema (issuePaths : List (List String × String))
  | accountExpired | businessError | success (payload : String)
  deriving DecidableEq, Repr

inductive Read
  | chunk (bytes : Nat) | failed | done (payload : Payload)
  deriving DecidableEq, Repr

inductive Outcome
  | ok (payload : String)
  | reject (code stage : String)
  deriving DecidableEq, Repr

def parsed : Payload → Outcome
  | .malformedJson => .reject "protocol" "parse-json"
  | .schema _ => .reject "protocol" "envelope"
  | .accountExpired => .reject "expired" "parse-json"
  | .businessError => .reject "protocol" "business-code"
  | .success v => .ok v

def read (size : Nat) : List Read → Option Outcome
  | [] => none
  | .failed :: _ => some (.reject "protocol" "read-body")
  | .done p :: _ => some (parsed p)
  | .chunk len :: xs => if acOversize (size+len) then some (.reject "protocol" "body-limit") else read (size+len) xs

structure Reply where
  status : Option Nat
  hasBody : Bool
  reads : List Read
  /-- Fixed observation of JS signal.aborted and the reason at the diagnostic. -/
  aborted : Bool
  timeoutError : Bool
  responseCode : Option Int
  businessCode : Option Int
  deriving Repr

def outcome (r : Reply) : Option Outcome :=
  match r.status with
  | none => some (.reject "no-response" "fetch")
  | some status =>
    if status = 401 then some (.reject "expired" "status")
    else if status < 200 || status ≥ 300 || !r.hasBody then some (.reject "network" "status")
    else read 0 r.reads

/-- Projection of a console.error entry: URL.pathname, status, stage, and
    errorCode. Optional codes, validation issues and aborted are public reads. -/
def diagnostic (op : Op) (r : Reply) : Option (String × Option Nat × String × String) := do
  if acSilent r.aborted r.timeoutError then none else
    let .reject code stage ← outcome r | none
    let path := if op = .content then "/api/v0/users/notifications/content" else acPath op.key
    return (path,r.status,stage,code)

structure LogEntry where
  label : String
  path : String
  status : Option Nat
  errorCode : String
  aborted : Option Bool := none
  stage : Option String := none
  code : Option Int := none
  bizCode : Option Int := none
  issues : Option (List (List String × String)) := none
  deriving DecidableEq, Repr

/-- Validation issues are reported only if envelope validation ran and failed.
    Response numeric codes are available only after JSON and code-schema parsing. -/
def fullLog (op : Op) (r : Reply) : Option LogEntry := do
  let (path,status,stage,code) ← diagnostic op r
  if stage = "fetch" then return ⟨"request failed",path,none,code,some r.aborted,none,none,none,none⟩
  if stage = "status" then return ⟨"request failed",path,status,code,none,none,none,none,none⟩
  let reached := stage = "envelope" || stage = "business-code" || code = "expired"
  let issues := if stage = "envelope" then r.reads.findSome? (fun
    | .done (.schema xs) => some xs | _ => none) else none
  return ⟨"response rejected",path,status,code,none,some stage,
    if reached then r.responseCode else none,if reached then r.businessCode else none,issues⟩

def observed (op : Op) (a : Arguments) (s : Option Stored) (ready : Bool) (reply : Reply) :=
  (send op a s ready).map fun r => (r.route,outcome reply,fullLog op reply)

theorem secret_substitution (op : Op) (a : Arguments) (s : Stored) (t : String)
    (ready : Bool) (r : Reply) :
    observed op a (some {s with grant := {s.grant with token := t}}) ready r =
    observed op a (some s) ready r := by
  cases ready <;> simp [observed,send,selectGrant,build]
  split <;> rfl

theorem read_over_limit (size n : Nat) (xs : List Read) (large : 65536 < size+n) :
    read size (.chunk n :: xs) = some (.reject "protocol" "body-limit") := by
  simp [read,acOversize]; omega

structure Attempt where
  started : Bool
  succeeded : Bool

/-- started is the nonaborted observation at loop entry and, on a retry, a
    completed delay. Failures consume the current attempt. -/
def revocations (g : Grant) : Nat → List Attempt → List Request
  | 0,_ | _,[] => []
  | n+1,o::os =>
    if !o.started then [] else
      build .logout {} g.token :: (if o.succeeded then [] else revocations g n os)

theorem retry_budget (g : Grant) (n : Nat) (ops : List Attempt) : (revocations g n ops).length ≤ n := by
  induction n generalizing ops with
  | zero => simp [revocations]
  | succ n ih =>
    cases ops with
    | nil => simp [revocations]
    | cons o os =>
      cases o with | mk start ok => cases start <;> cases ok <;> simp [revocations,ih]

theorem every_revocation_bound (g : Grant) (n : Nat) (os : List Attempt) (r : Request)
    (sent : r ∈ revocations g n os) :
    r = build .logout {} g.token := by
  induction n generalizing os with
  | zero => simp [revocations] at sent
  | succ n ih =>
    cases os with
    | nil => simp [revocations] at sent
    | cons o rest =>
      cases o with | mk start ok =>
        cases start <;> cases ok <;> simp [revocations] at sent <;> grind

theorem default_logout (g : Grant) (ops : List Attempt) :
    (revocations g (acLimit.toNat+1) ops).length ≤ 6 ∧
      ∀ r ∈ revocations g (acLimit.toNat+1) ops, r.credential = ("x-dsh-auth-token",g.token) ∧
        r.route.target = "https://platform.deepseek.com/auth-api/v0/users/logout" ∧ r.route.redirect = "error" := by
  refine ⟨retry_budget _ 6 _,?_⟩
  intro r sent
  rw [every_revocation_bound _ _ _ _ sent]
  exact ⟨rfl,rfl,rfl⟩

/-- signOut verifies the captured record, awaits deletion, then schedules
    revoke unless the provider has closed. Remote failure only affects retries. -/
def logoutTrace (record : Option Stored) (deleted live : Bool) (schedule : List Attempt) :=
  if deleted && live then (selectGrant record).toList.flatMap
    (fun g => revocations g (acLimit.toNat+1) schedule) else []

theorem logout_dispatch_evidence (stored : Option Stored) (deleted live : Bool)
    (os : List Attempt) (r : Request) (sent : r ∈ logoutTrace stored deleted live os) :
    deleted = true ∧ live = true ∧ ∃ s, stored = some s ∧ s.kind = "grant" ∧
      s.valid = true ∧ s.grant.issuer = platform ∧ r = build .logout {} s.grant.token := by
  cases deleted <;> cases live <;> simp [logoutTrace] at sent
  obtain ⟨g,matchGrant,inTrace⟩ := sent
  obtain ⟨s,recorded,k,v,issuer,rfl⟩ := (selection_iff ..).mp matchGrant
  exact ⟨rfl,rfl,s,recorded,k,v,issuer,every_revocation_bound _ _ _ _ inTrace⟩

/-- Result of decoding field types in the credential record. The native URL
    parser supplies the optional validated issuer. Type mismatches yield none. -/
structure Fields where
  kind : String
  version : Option Int
  token : Option String
  issuer : Option String

def stored (f : Fields) : Option Stored := do
  let token ← f.token
  let issuer ← f.issuer
  return ⟨f.kind,f.version == some acGrantVersion && !token.isEmpty,⟨issuer,token⟩⟩

theorem fields_iff (f : Fields) (g : Grant) : selectGrant (stored f) = some g ↔
    f.kind = "grant" ∧ f.version = some 1 ∧ f.token = some g.token ∧ g.token.isEmpty = false ∧
      f.issuer = some platform ∧ g.issuer = platform := by
  cases ht : f.token <;> cases hi : f.issuer <;> cases g <;>
    simp [stored,ht,hi,selectGrant,acIssuerMismatch,acGrantVersion]
  all_goals grind

theorem authenticated_fetch (f : Fields) (c : Client) (op : Op) (a : Arguments) (ready : Bool)
    (r : Request) (sent : send op a (stored f) ready = some r) :
    ready = true ∧ f.kind = "grant" ∧ f.version = some 1 ∧ f.issuer = some platform ∧
      f.token = some r.credential.2 ∧ r.credential.2.isEmpty = false ∧
      r.route.origin = recipient op ∧ r.route.redirect = "error" ∧
      (headers c r).filter (fun h => h.1 == "x-dsh-auth-token") = [("x-dsh-auth-token",r.credential.2)] := by
  obtain ⟨live,s,eq,k,v,issuer,rfl⟩ := dispatch_evidence _ _ _ _ _ sent
  have chosen : selectGrant (stored f) = some s.grant :=
    (selection_iff ..).mpr ⟨s,eq,k,v,issuer,rfl⟩
  obtain ⟨kind,ver,t,valid,org,_⟩ := (fields_iff ..).mp chosen
  have target := destination_and_header op a s.grant.token
  exact ⟨live,kind,ver,org,t,valid,target.1,target.2.2.1,only_grant_header ..⟩

theorem fields_public_equal (f : Fields) (left right : String) (sameValidity : left.isEmpty = right.isEmpty)
    (op : Op) (a : Arguments) (ready : Bool) (reply : Reply) :
    observed op a (stored {f with token := some left}) ready reply =
    observed op a (stored {f with token := some right}) ready reply := by
  cases hi : f.issuer with
  | none => simp [stored]
  | some issuer =>
    simpa [stored,hi,sameValidity] using
      secret_substitution op a ⟨f.kind,f.version == some acGrantVersion && !right.isEmpty,⟨issuer,right⟩⟩ left ready reply

end HarnessSecurity.AccountRoute
