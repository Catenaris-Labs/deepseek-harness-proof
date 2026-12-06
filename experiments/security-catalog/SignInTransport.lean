import AccountRoute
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

end HarnessSecurity.SignInTransport
