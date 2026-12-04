import PiOAuth
import «PiGrantProgram.types»

namespace HarnessSecurity.PiGrant
open JsText Pure

/-- Non-string properties all project to none. Extra JSON properties are never read. -/
structure Fields where
  idToken : Option String
  access : Option String
  refresh : Option String
  scope : Option String
  seconds : Option Float

structure Grant where
  access : String
  refresh : String
  client : String
  scopes : List String
  expires : Float

def invalid (s : Option String) : Bool := pgInvalid s.isSome ((s.getD "").toList.all whitespace)
def scopes (s : Option String) : List String :=
  ((s.getD "").splitToList whitespace).filter (!·.isEmpty)
def badTime (s : Option Float) : Bool :=
  let x := s.getD 0
  pgBadExpiry s.isSome x.isFinite (decide (x ≤ 0))

def reason (codeFlow : Bool) (f : Fields) : Option String :=
  if codeFlow && invalid f.idToken then some pgId
  else if invalid f.access then some (pgField "access_token")
  else if invalid f.refresh then some (pgField "refresh_token")
  else if invalid f.scope then some (pgField "scope")
  else if badTime f.seconds then some pgExpiry
  else if !(scopes f.scope).contains pgScope then some pgMissingScope
  else none

def projected (now : Float) (client : String) (f : Fields) : Grant :=
  ⟨f.access.getD "", f.refresh.getD "", client, scopes f.scope,
    now + f.seconds.getD 0 * 1000 - Float.ofInt pgMargin⟩

/-- Observations of fetch and its body readers. Error projections contain the
    eventual message/string shown by the caller; a text-read rejection is none. -/
inductive Response where
  | thrown (message : String)
  | http (status : Nat) (statusText : String) (text : Option String)
  | nonObject
  | object (fields : Fields)

def decode (codeFlow : Bool) (client : String) (now : Float) : Response → Except String Grant
  | .thrown e => .error e
  | .http s label text =>
    let body := text.getD ""
    .error (pgHttp (toString s) (if body.isEmpty then label else body))
  | .nonObject => .error pgObject
  | .object f => match reason codeFlow f with
    | some e => .error e
    | none => .ok (projected now client f)

theorem reason_clear (k : Bool) (f : Fields) :
    reason k f = none ↔ (k && invalid f.idToken) = false ∧ invalid f.access = false ∧
      invalid f.refresh = false ∧ invalid f.scope = false ∧ badTime f.seconds = false ∧
      (scopes f.scope).contains pgScope = true := by
  simp [reason,ite_eq_iff]

theorem accepted_fields (k : Bool) (client : String) (now : Float) (r : Response) (g : Grant) :
    decode k client now r = .ok g ↔ ∃ f, r = .object f ∧ reason k f = none ∧ g = projected now client f := by
  cases r with
  | object f =>
    cases h : reason k f <;> simp [decode,h,eq_comm]
  | _ => simp [decode]

inductive StoreStage where
  | beforeWrite (detail : String) (abort : Option String)
  | writingFailed (detail : String) (abort : Option String)
  | afterWriteFailed (detail : String) (abort : Option String)
  | syncingFailed
  | completed

inductive View where
  | show (message : String)
  | back
  | finish
  deriving Repr, DecidableEq

def generic (name msg : String) : View :=
  if msg = "Login cancelled" then .back else .show (pgDialog name msg)

def storeError (id detail : String) (abort : Option String) : String :=
  let base := pgStore id
  let t := trim detail
  abort.getD (if t.isEmpty || base.contains t then base else base ++ ": " ++ t)

structure Result where
  writeArg : Option Grant
  writeReturned : Bool
  view : View

/-- Start after the login provider receives the token endpoint result. A rejected
    provider operation can be masked by cancellation. Storage stages refer to
    the credential-containing write; initialization may separately create {}. -/
def finish (id name : String) (cancelOnProviderError : Bool) (stage : StoreStage) :
    Except String Grant → Result
  | .error e => ⟨none,false,generic name (if cancelOnProviderError then "Login cancelled" else e)⟩
  | .ok g =>
    match stage with
    | .beforeWrite e a => ⟨none,false,generic name (storeError id e a)⟩
    | .writingFailed e a => ⟨some g,false,generic name (storeError id e a)⟩
    | .afterWriteFailed e a => ⟨some g,true,generic name (storeError id e a)⟩
    | .syncingFailed => ⟨some g,true,.show (pgSyncDialog name (pgSync id))⟩
    | .completed => ⟨some g,true,.finish⟩

def attempted : StoreStage → Bool
  | .beforeWrite .. => false
  | _ => true

def returned : StoreStage → Bool
  | .afterWriteFailed .. | .syncingFailed | .completed => true
  | _ => false

theorem file_argument (id name client : String) (now : Float) (r : Response) (s : StoreStage)
    (cancel : Bool) (g : Grant) :
    (finish id name cancel s (decode true client now r)).writeArg = some g ↔
      attempted s = true ∧ ∃ f, r = .object f ∧ reason true f = none ∧ g = projected now client f := by
  rw [← accepted_fields]
  cases h : decode true client now r <;> cases s <;> simp [finish,attempted]

theorem file_returned (id name client : String) (now : Float) (r : Response) (s : StoreStage)
    (cancel : Bool) :
    (finish id name cancel s (decode true client now r)).writeReturned = true ↔
      returned s = true ∧ ∃ f, r = .object f ∧ reason true f = none := by
  have ok : (∃ g, decode true client now r = .ok g) ↔ ∃ f, r = .object f ∧ reason true f = none := by
    simp [accepted_fields]
  rw [← ok]
  cases h : decode true client now r <;> cases s <;> simp [finish,returned]

theorem validated_secret_substitution (id name client : String) (now : Float)
    (s : StoreStage) (cancel : Bool) (f t : Fields)
    (aid : invalid f.idToken = invalid t.idToken) (access : invalid f.access = invalid t.access)
    (refresh : invalid f.refresh = invalid t.refresh) (scope : f.scope = t.scope) (time : f.seconds = t.seconds) :
    let a := finish id name cancel s (decode true client now (.object f))
    let b := finish id name cancel s (decode true client now (.object t))
    a.view = b.view ∧ a.writeArg.isSome = b.writeArg.isSome ∧ a.writeReturned = b.writeReturned := by
  have same : reason true f = reason true t := by simp [reason,aid,access,refresh,scope,time]
  cases h : reason true t <;> cases s <;> simp [decode,same,h,finish]

theorem http_failure_view (id name client label : String) (now : Float) (status : Nat)
    (text : Option String) (s : StoreStage) :
    (finish id name false s (decode true client now (.http status label text))).view =
      generic name (pgHttp (toString status) (if (text.getD "").isEmpty then label else text.getD "")) := rfl

/-- The Models waiter and the provider can observe cancellation at different
    times. A winning abort prevents the subsequent call to credentials.modify. -/
inductive Winner where
  | provider (cancelOnError : Bool)
  | caller (message : String)

def login (id name client : String) (now : Float) (r : Response) (s : StoreStage) : Winner → Result
  | .provider cancel => finish id name cancel s (decode true client now r)
  | .caller msg => ⟨none,false,generic name msg⟩

/-- Observed JSON fields of an OAuth record. Binary64 values are compared by
    their bits; JSON.stringify renders a nonfinite expiry as null. -/
structure StoredGrant where
  kind : String
  access : String
  refresh : String
  client : String
  scopes : List String
  expiryBits : Option Nat
  deriving Repr, DecidableEq

def disk (g : Grant) : StoredGrant :=
  ⟨"oauth",g.access,g.refresh,g.client,g.scopes,
    if g.expires.isFinite then some g.expires.toBits.toNat else none⟩

/-- The contents supplied to writeFileSync. Other enumerable properties of the
    parsed JSON object are left as opaque JSON values. -/
def document {α : Type} (before : String → Option α) (encode : StoredGrant → α)
    (id : String) (out : Result) : Option (String → Option α) :=
  out.writeArg.map (fun g key => if key = id then some (encode (disk g)) else before key)

theorem document_exact {α : Type} (before : String → Option α) (encode : StoredGrant → α)
    (id name client : String) (now : Float) (r : Response) (s : StoreStage) (w : Winner)
    (doc : String → Option α) :
    document before encode id (login id name client now r s w) = some doc ↔
      (∃ c, w = .provider c) ∧ attempted s = true ∧ ∃ f, r = .object f ∧ reason true f = none ∧
      doc = (fun key => if key = id then some (encode (disk (projected now client f))) else before key) := by
  cases w with
  | caller msg => simp [document,login]
  | provider c =>
    cases h : (finish id name c s (decode true client now r)).writeArg with
    | none =>
      simp [document,login,h]
      intro attempt f hr ok
      have has := (file_argument id name client now r s c (projected now client f)).2
        ⟨attempt,f,hr,ok,rfl⟩
      simp [h] at has
    | some g =>
      obtain ⟨attempt,f,rfl,ok,rfl⟩ := (file_argument ..).1 h
      simp [document,login,h,attempt,ok,eq_comm]

theorem login_disclosure (id name client : String) (now : Float) (s : StoreStage) (w : Winner)
    (a b : Fields) (hi : invalid a.idToken = invalid b.idToken)
    (ha : invalid a.access = invalid b.access) (hr : invalid a.refresh = invalid b.refresh)
    (hs : a.scope = b.scope) (ht : a.seconds = b.seconds) :
    let x := login id name client now (.object a) s w
    let y := login id name client now (.object b) s w
    x.view = y.view ∧ x.writeArg.isSome = y.writeArg.isSome ∧ x.writeReturned = y.writeReturned := by
  cases w with
  | provider c => exact validated_secret_substitution _ _ _ _ _ _ _ _ hi ha hr hs ht
  | caller _ => exact ⟨rfl,rfl,rfl⟩

/-- External observations in the order used by the async file backend.
    A compromised lock is checked before the signal at both checkpoints. -/
structure Check where
  compromised : Option String := none
  aborted : Option String := none
  deriving Inhabited

def check (c : Check) : Option String := c.compromised.or c.aborted

structure IORead where
  openError : Option String := none
  afterLock : Check := {}
  prepareError : Option String := none
  beforeWrite : Check := {}
  writeError : Option String := none
  afterWriteCompromised : Option String := none
  cacheError : Option String := none
  abortAtCatch : Option String := none
  syncFailed : Bool := false
  deriving Inhabited

def early (io : IORead) := io.openError.or ((check io.afterLock).or (io.prepareError.or (check io.beforeWrite)))

def stageOf (io : IORead) : StoreStage :=
  match early io with
  | some e => .beforeWrite e io.abortAtCatch
  | none => match io.writeError with
    | some e => .writingFailed e io.abortAtCatch
    | none => match io.afterWriteCompromised.or io.cacheError with
      | some e => .afterWriteFailed e io.abortAtCatch
      | none => if io.syncFailed then .syncingFailed else .completed

theorem early_clear (io : IORead) : early io = none ↔
    io.openError = none ∧ io.afterLock.compromised = none ∧ io.afterLock.aborted = none ∧
    io.prepareError = none ∧ io.beforeWrite.compromised = none ∧ io.beforeWrite.aborted = none := by
  simp [early,check,and_assoc]

theorem file_stages (io : IORead) :
    (attempted (stageOf io) = true ↔ early io = none) ∧
    (returned (stageOf io) = true ↔ early io = none ∧ io.writeError = none) := by
  cases a : early io <;> cases b : io.writeError <;>
    cases c : io.afterWriteCompromised.or io.cacheError <;>
    cases d : io.syncFailed <;> simp [stageOf,a,b,c,d,attempted,returned]

theorem login_file (id name client : String) (now : Float) (r : Response) (io : IORead) (w : Winner) :
    (login id name client now r (stageOf io) w).writeReturned = true ↔
    (∃ c, w = .provider c) ∧ early io = none ∧ io.writeError = none ∧
      ∃ f, r = .object f ∧ reason true f = none := by
  cases w with
  | caller msg => simp [login]
  | provider c => simp [login,file_returned,(file_stages io).2,and_assoc]

theorem login_finished (id name client : String) (now : Float) (r : Response) (io : IORead) (w : Winner) :
    (login id name client now r (stageOf io) w).view = .finish ↔
    (∃ c, w = .provider c) ∧ early io = none ∧ io.writeError = none ∧
    io.afterWriteCompromised = none ∧ io.cacheError = none ∧ io.syncFailed = false ∧
    ∃ f, r = .object f ∧ reason true f = none := by
  have never (s : String) : generic name s ≠ .finish := by simp [generic,ite_eq_iff]
  have ok : (∃ g, decode true client now r = .ok g) ↔ ∃ f, r = .object f ∧ reason true f = none := by
    simp [accepted_fields]
  rw [← ok]
  cases w with
  | caller msg => simp [login,never]
  | provider c =>
    cases resp : decode true client now r <;> cases a : early io <;>
      cases b : io.writeError <;> cases late : io.afterWriteCompromised <;>
      cases cache : io.cacheError <;> cases d : io.syncFailed <;>
      simp [login,finish,stageOf,resp,a,b,late,cache,d,never]

def line : View → Option String
  | .show message => some (pgErrorLine message)
  | _ => none

def chat (client : String) (now : Float) (r : Response) (io : IORead) (w : Winner) :=
  line (login pgProvider pgName client now r (stageOf io) w).view

def explanation (label : String) (body : Option String) :=
  if (body.getD "").isEmpty then label else body.getD ""

private theorem http_not_cancelled (status detail : String) : pgHttp status detail ≠ "Login cancelled" := by
  intro h
  have first := congrArg (fun s : String => s.toList.head?) h
  simp [pgHttp,String.toList_append] at first

/-- With status and selected provider fixed, the public error line determines
    the complete fallback-or-body text. -/
theorem http_chat_iff (client : String) (now : Float) (status : Nat) (a b : String)
    (x y : Option String) (io : IORead) :
    chat client now (.http status a x) io (.provider false) =
      chat client now (.http status b y) io (.provider false) ↔ explanation a x = explanation b y := by
  change line (generic pgName (pgHttp (toString status) (explanation a x))) =
    line (generic pgName (pgHttp (toString status) (explanation b y))) ↔ _
  simp only [generic, http_not_cancelled, ↓reduceIte]
  simp [line,pgErrorLine,pgDialog,pgHttp,String.append_assoc]

theorem chat_substitution (client : String) (now : Float) (io : IORead) (w : Winner)
    (a b : Fields) (hi : invalid a.idToken = invalid b.idToken)
    (ha : invalid a.access = invalid b.access) (hr : invalid a.refresh = invalid b.refresh)
    (hs : a.scope = b.scope) (ht : a.seconds = b.seconds) :
    chat client now (.object a) io w = chat client now (.object b) io w :=
  congrArg line (login_disclosure pgProvider pgName client now (stageOf io) w a b hi ha hr hs ht).1

/-- The server's ID token is checked for presence on an exchange. Substituting
    another ID token of the same validity leaves even the private write unchanged. -/
theorem id_token_erasure (client : String) (now : Float) (k : Bool) (f : Fields) (v : Option String)
    (h : invalid v = invalid f.idToken) :
    decode k client now (.object {f with idToken := v}) = decode k client now (.object f) := by
  simp [decode,reason,h,projected]

end HarnessSecurity.PiGrant
