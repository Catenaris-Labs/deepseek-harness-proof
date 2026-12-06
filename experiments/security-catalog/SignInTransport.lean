import AccountRoute
import SignInExchange
import «SignInTransportProgram.types»

namespace HarnessSecurity.SignInTransport
open Pure

/-- URL fields are the Node URL parser's outputs. An absent host/URL is a parse failure.
    State comparison is on decoded text; the server's expected state is base64url ASCII. -/
structure Callback where
  hostHref : Option String
  route : Option (String × String)
  verb : String
  states : List String
  codes : List String
  aborted : Bool
  phase : String
  deriving Repr

structure Listener where
  hostHref : String
  origin : String
  state : String

inductive Reply | delegate | bad | stale | accept (code : String) deriving DecidableEq, Repr

def classify (l : Listener) (r : Callback) (occupied : Bool) : Reply := Id.run do
  if r.hostHref != some l.hostHref then return .delegate
  let some (origin,path) := r.route | return .bad
  if loginWrongRoute origin l.origin path then return .delegate
  let code := r.codes.head?.getD ""
  if loginRejectInput r.verb (r.states.head?.getD "" == l.state) (!code.isEmpty)
      r.states.length r.codes.length then return .bad
  if loginStaleCallback r.aborted occupied r.phase then return .stale
  return .accept code

theorem accepted_iff (l : Listener) (r : Callback) (occupied : Bool) (code : String) :
    classify l r occupied = .accept code ↔
      r.hostHref = some l.hostHref ∧ r.route = some (l.origin,"/oauth/callback") ∧
      r.verb = "GET" ∧ r.states = [l.state] ∧ r.codes = [code] ∧ code ≠ "" ∧
      r.aborted = false ∧ occupied = false ∧ r.phase = "waiting-browser" := by
  cases r with
  | mk host route verb states codes aborted phase =>
    cases route with
    | none => simp [classify]; grind
    | some route =>
      obtain ⟨origin,path⟩ := route
      cases states with
      | nil => simp [classify,loginWrongRoute,loginRejectInput]; grind
      | cons state states =>
        cases codes with
        | nil => simp [classify,loginWrongRoute,loginRejectInput]; grind
        | cons val codes =>
          simp [classify,loginWrongRoute,loginRejectInput,loginStaleCallback,
            List.length_eq_zero_iff]; grind

/-- The assignment of the response handle and resolution of the promise occur in one
    synchronous handler turn. Subsequent invocations cannot replace its value. -/
def first (l : Listener) : List Callback → Option String
  | [] => none
  | r :: rs => match classify l r false with
    | .accept code => some code
    | _ => first l rs

theorem first_append (l : Listener) (xs ys : List Callback) :
    first l (xs ++ ys) = (first l xs).or (first l ys) := by
  induction xs with
  | nil => rfl
  | cons r rs ih => cases h : classify l r false <;> simp [first,h,ih]

theorem first_witness (l : Listener) (rs : List Callback) (c : String) (h : first l rs = some c) :
    ∃ r ∈ rs, classify l r false = .accept c := by
  induction rs with
  | nil => simp [first] at h
  | cons r rs ih =>
    cases hr : classify l r false with
    | accept value => simp [first,hr] at h; exact ⟨r,List.mem_cons_self,by simp [hr,h]⟩
    | _ => simp [first,hr] at h; obtain ⟨q,hq,hc⟩ := ih h; exact ⟨q,List.mem_cons_of_mem _ hq,hc⟩

inductive Stage | init | exchange | cancel deriving DecidableEq, Repr

def Stage.route : Stage → String
  | .init => loginInitRoute | .exchange => loginExchangeRoute | .cancel => loginCancelRoute

structure Attempt where
  listener : Listener
  challenge : String
  verifier : String
  locale : String
  source : String
  deviceId : String
  model : String
  os : String

structure Request where
  url : String
  verb : String
  redirect : String
  fields : Array String
  deriving DecidableEq, Repr

def request (s : Stage) (fields : Array String) : Request :=
  ⟨loginTarget AccountRoute.platform s.route, loginVerb, loginRedirect, fields⟩

def initRequest (a : Attempt) := request .init (loginInitBody a.challenge a.listener.state
  (a.listener.origin ++ "/oauth/callback") a.locale a.source)

def exchange (a : Attempt) (callbacks : List Callback) : Option Request := do
  let code ← first a.listener callbacks
  return request .exchange (loginExchangeBody code a.verifier (a.listener.origin ++ "/oauth/callback")
    a.deviceId a.model a.os)

def cancel (a : Attempt) (aborted closed : Bool) (id : Option String) : Option Request := do
  if !aborted || closed then none else
    let value ← id
    return request .cancel (loginCancelBody value a.verifier)

theorem fixed_recipient (s : Stage) (fields : Array String) :
    (request s fields).url = "https://platform.deepseek.com/auth-api/v0/dsh/" ++ s.route ∧
    (request s fields).verb = "POST" ∧ (request s fields).redirect = "error" := by
  cases s <;> exact ⟨rfl,rfl,rfl⟩

theorem init_fields (a : Attempt) : (initRequest a).fields =
    #["code_challenge",a.challenge,"code_challenge_method","S256","state",a.listener.state,
      "redirect_uri",a.listener.origin ++ "/oauth/callback","locale",a.locale,"login_source",a.source] := rfl

theorem exchange_evidence (a : Attempt) (rs : List Callback) (out : Request)
    (h : exchange a rs = some out) :
    ∃ c r, r ∈ rs ∧ classify a.listener r false = .accept c ∧
      out = request .exchange #["code",c,"code_verifier",a.verifier,
        "redirect_uri",a.listener.origin ++ "/oauth/callback","device_id",a.deviceId,
        "device_model",a.model,"os_version",a.os] := by
  cases hf : first a.listener rs with
  | none => simp [exchange,hf] at h
  | some c =>
    obtain ⟨r,hr,hc⟩ := first_witness _ _ _ hf
    exact ⟨c,r,hr,hc,by simpa [exchange,hf,loginExchangeBody] using h.symm⟩

/-- Once a code is accepted, appending any sequence of later callbacks preserves
    the entire exchange request, including its destination and verifier. -/
theorem exchange_stable (a : Attempt) (rs later : List Callback) (out : Request)
    (h : exchange a rs = some out) : exchange a (rs ++ later) = some out := by
  cases hf : first a.listener rs with
  | none => simp [exchange,hf] at h
  | some c => simpa [exchange,first_append,hf] using h

theorem cancel_iff (a : Attempt) (aborted closed : Bool) (id : Option String) (out : Request) :
    cancel a aborted closed id = some out ↔ aborted = true ∧ closed = false ∧
      ∃ v, id = some v ∧ out = request .cancel #["authorize_id",v,"code_verifier",a.verifier] := by
  cases aborted <;> cases closed <;> cases id <;> simp [cancel,loginCancelBody,eq_comm]

/-- A failed read or missing record has no device identity. For a returned
    record, the optional identity is the result of parsing its payload with Zod. -/
inductive DeviceRead | missing | record (kind : String) (parsedId : Option String)
  deriving DecidableEq, Repr

def DeviceRead.identity : DeviceRead → Option String
  | .missing => none
  | .record kind id => if loginDeviceRejected kind then none else id

structure Checkpoints where
  /-- Lifetime signal when the continuation resumes after awaiting the code. -/
  abortedAtCode : Bool
  /-- Cancellation since the check, including synchronous phase listeners. -/
  cancelledDuringRead : Bool
  /-- The request's own timeout at Fetch entry. -/
  timedOut : Bool

def fetchCall (a : Attempt) (rs : List Callback) (g : Checkpoints) (d : DeviceRead) :
    Option (Request × Bool) := do
  if g.abortedAtCode then none else
    let id ← d.identity
    let req ← exchange {a with deviceId := id} rs
    return (req, g.cancelledDuringRead || g.timedOut)

/-- Requests eligible to enter Fetch's network path after its pre-abort
    check. Network completion and later cancellation remain separate. -/
def eligible (a : Attempt) (rs : List Callback) (g : Checkpoints) (d : DeviceRead) : Option Request := do
  let (req,aborted) ← fetchCall a rs g d
  if loginPreAborted aborted then none else some req

theorem fetch_iff (a : Attempt) (rs : List Callback) (g : Checkpoints) (d : DeviceRead)
    (req : Request) (signal : Bool) :
    fetchCall a rs g d = some (req,signal) ↔ g.abortedAtCode = false ∧
      ∃ id, d = .record "grant" (some id) ∧ exchange {a with deviceId := id} rs = some req ∧
        (g.cancelledDuringRead || g.timedOut) = signal := by
  cases d with
  | missing => simp [fetchCall,DeviceRead.identity]
  | record kind id =>
    cases id with
    | none => simp [fetchCall,DeviceRead.identity,loginDeviceRejected]
    | some id =>
      cases he : exchange {a with deviceId := id} rs <;>
        simp [fetchCall,DeviceRead.identity,loginDeviceRejected,he] <;> grind

theorem eligible_iff (a : Attempt) (rs : List Callback) (g : Checkpoints) (d : DeviceRead) (req : Request) :
    eligible a rs g d = some req ↔ g.abortedAtCode = false ∧
      g.cancelledDuringRead = false ∧ g.timedOut = false ∧
      ∃ id, d = .record "grant" (some id) ∧ exchange {a with deviceId := id} rs = some req := by
  have h : eligible a rs g d = some req ↔ fetchCall a rs g d = some (req,false) := by
    cases hc : fetchCall a rs g d with
    | none => simp [eligible,hc,loginPreAborted]
    | some p => obtain ⟨r,s⟩ := p; cases s <;> simp [eligible,hc,loginPreAborted]
  rw [h,fetch_iff]
  grind

/-- Candidate Locations admitted by the status/mode branch. Further URL and
    transport checks apply inside httpRedirectFetch when following is enabled. -/
def redirectCandidates (mode : String) : List (Int × String) → List String
  | [] => []
  | (status,location) :: tail =>
    if loginHttpRedirect status && loginFollow mode then location :: redirectCandidates mode tail else []

theorem stock_redirects_stop (s : Stage) (fields : Array String) (responses : List (Int × String)) :
    redirectCandidates (request s fields).redirect responses = [] := by
  cases responses with
  | nil => rfl
  | cons pair tail =>
    obtain ⟨status,location⟩ := pair
    simp [redirectCandidates,request,loginRedirect,loginFollow]

/-- Compose an observed successful platform reply with the account's grant
    writer. The reply is supplied by the environment for the eligible request. -/
def writeAfterReply (a : Attempt) (rs : List Callback) (g : Checkpoints) (d : DeviceRead)
    (reply : Request → Option (SignInExchange.Exchange × String)) : Option SignInExchange.Write := do
  let req ← eligible a rs g d
  let (x,token) ← reply req
  SignInExchange.writing {x with origin := AccountRoute.platform} token

theorem write_from_bound_callback (a : Attempt) (rs : List Callback) (g : Checkpoints) (d : DeviceRead)
    (reply : Request → Option (SignInExchange.Exchange × String)) (w : SignInExchange.Write)
    (h : writeAfterReply a rs g d reply = some w) :
    g.abortedAtCode = false ∧ g.cancelledDuringRead = false ∧ g.timedOut = false ∧
    ∃ id c r req x token, d = .record "grant" (some id) ∧ r ∈ rs ∧
      classify a.listener r false = .accept c ∧
      req = request .exchange #["code",c,"code_verifier",a.verifier,
        "redirect_uri",a.listener.origin ++ "/oauth/callback","device_id",id,"device_model",a.model,"os_version",a.os] ∧
      reply req = some (x,token) ∧ x.store.gate.canWrite = true ∧
      w = ⟨"deepseek-account-platform/default","grant",1,token,AccountRoute.platform⟩ := by
  cases he : eligible a rs g d with
  | none => simp [writeAfterReply,he] at h
  | some req =>
    obtain ⟨hc,hd,ht,id,hi,hr⟩ := (eligible_iff ..).mp he
    obtain ⟨c,r,hm,ha,hb⟩ := exchange_evidence _ _ _ hr
    cases hp : reply req with
    | none => simp [writeAfterReply,he,hp] at h
    | some p =>
      obtain ⟨x,token⟩ := p
      simp only [writeAfterReply,he,hp,Bind.bind,Option.bind] at h
      obtain ⟨_,hg,hw⟩ := (SignInExchange.writes_exactly ..).mp h
      exact ⟨hc,hd,ht,id,c,r,req,x,token,hi,hm,ha,hb,hp,hg,hw⟩

end HarnessSecurity.SignInTransport
