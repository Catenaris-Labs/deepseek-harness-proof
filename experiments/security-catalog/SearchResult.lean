import WebEgress
import «SearchResultProgram.types»

namespace HarnessSecurity.SearchResult
open Lean WebEgress Authorization Pure

structure Item where
  tag : String
  url : String
  title : Option String
  snippet : Option String
  date : Option String
  deriving BEq

inductive Block
  | citations (values : List (String × String))
  | results (items : List Item)
  | other
  deriving BEq

structure Source where
  url : String
  title : Option String
  snippet : Option String
  date : Option String
  deriving BEq

def nonempty (s : Option String) := s.filter (!·.isEmpty)

def rows (blocks : List Block) : List Source := Id.run do
  let cites := blocks.flatMap fun | .citations vs => vs | _ => []
  let items := blocks.flatMap fun | .results xs => xs | _ => []
  let mut found : List Source := []
  for item in items do
    if !(srSkip item.tag item.url (found.any (·.url == item.url))) then
      let fallback := fun _ => (cites.find? fun (url,s) => url == item.url && !s.isEmpty).map Prod.snd
      found := found ++ [⟨item.url,nonempty item.title,(nonempty item.snippet).orElse fallback,nonempty item.date⟩]
  return found

def line (hostname : String → String) (s : Source) :=
  let details := [s.snippet, s.date.map srPublished].filterMap id
  srLine (s.title.getD (hostname s.url)) s.url (if details.isEmpty then "" else srSuffix (String.intercalate " " details))

structure Page where
  sources : List Source
  truncated : Bool
  rendered : String
  deriving BEq

def renderPage (hostname : String → String) (visible : List Source) (clipped : Bool) : Page :=
  let body := if visible.isEmpty then srEmpty else srSources (String.intercalate "\n" (visible.map (line hostname)))
  ⟨visible,clipped,String.intercalate "\n\n" ([srNotice,body] ++
    (if clipped then [srTruncated (toString visible.length)] else []) ++ [srCite])⟩

def page (hostname : String → String) (cap : Nat) (blocks : List Block) : Page :=
  let allRows := rows blocks
  let visible := allRows.take cap
  let clipped := decide (cap < allRows.length)
  renderPage hostname visible clipped

structure Failure where
  code : String
  message : String
  deriving BEq

/-- Error identity and exception stringification come from the JS runtime.
    Signals are sampled where a rejected fetch or rejected body read is handled. -/
structure Fault where
  text : String
  caller : Bool
  revoked : Bool
  abortError : Bool
  webErrorMessage : Option String := none
  deriving BEq

def interrupted (e : Fault) : Option Failure :=
  if e.caller then some ⟨srAbortedCode,srAborted⟩
  else if e.revoked then some ⟨srSignedOutCode,srSignedOut⟩
  else if e.abortError then some ⟨srAbortedCode,srAborted⟩ else none

/-- HTTP error documents are typed according to AnthropicError. Missing/null
    message leaves become none. A failed read has a separate interruption path. -/
inductive ErrorBody
  | direct (s : String)
  | nested (inner outer : Option String)
  | unreadable (e : Fault)
  deriving BEq

inductive Wire
  | failedFetch (e : Fault)
  | http (status : Nat) (body : ErrorBody)
  | failedBody (e : Fault)
  | ok (blocks : List Block)
  deriving BEq

inductive Result | failure (error : Failure) | success (data : Page)
  deriving BEq
structure Finished where
  rejectCalled : Bool
  result : Result
  deriving BEq

def endpointFailure (quoted msg : String) : Failure := ⟨srEndpointCode,srEndpoint msg quoted⟩

def finish (quoted : String) (hostname : String → String) (cap : Nat) (kind : String)
    (hasReject : Bool) (reply : Wire) : Finished :=
  match reply with
  | .failedFetch e => ⟨false,.failure ((interrupted e).getD (endpointFailure quoted (srFetchFailed e.text)))⟩
  | .failedBody e => ⟨false,.failure ((interrupted e).getD
      (endpointFailure quoted (e.webErrorMessage.getD (srBadBody e.text))))⟩
  | .http status body =>
    let (detail,stop) : Option String × Option Failure := match body with
      | .direct s => (some s,none)
      | .nested s outer => (s <|> outer,none)
      | .unreadable e => (none,interrupted e)
    let msg := srHttp (toString status) ++ ((nonempty detail).map srDetail).getD ""
    let rejectAccount := srReject status kind
    let fallback := if rejectAccount then ⟨srRejectedCode,srRejected msg⟩ else endpointFailure quoted msg
    ⟨rejectAccount && hasReject,.failure (stop.getD fallback)⟩
  | .ok blocks =>
    if blocks.any (fun | .results _ => true | _ => false) then ⟨false,.success (page hostname cap blocks)⟩
    else ⟨false,.failure (endpointFailure quoted srNoResultsBlock)⟩

theorem invalidates_exactly_rejected_account (quoted : String) (host : String → String) (cap : Nat)
    (kind : String) (handler : Bool) (r : Wire) :
    (finish quoted host cap kind handler r).rejectCalled = true ↔
      handler = true ∧ kind = "account" ∧ ∃ b, r = .http 401 b := by
  cases r with
  | http status body =>
    cases body <;> simp [finish,srReject] <;> grind
  | ok blocks => simp [finish]; split <;> simp
  | _ => simp [finish]

private def sourceJson (s : Source) := Json.mkObj <|
  [("url",toJson s.url)] ++ ([("title",s.title),("snippet",s.snippet),("publishedAt",s.date)].filterMap
    fun (name,v) => v.map fun text => (name,toJson text))

/-- Executed body of the registered tool, before post-execute policies. For
    these provider results replay metadata equals the canonical value. -/
def envelope : Result → Json
  | .failure e =>
    let info := Json.mkObj [("name",toJson "WebError"),("code",toJson e.code)]
    let content := Json.mkObj [("type",toJson "text"),("text",toJson (srErrorContent e.message))]
    Json.mkObj [("content",Json.arr #[content]),("isError",toJson true),
      ("error",Json.mkObj [("message",toJson e.message),("info",info)])]
  | .success p =>
    let value := Json.mkObj [("sources",Json.arr ((p.sources.map sourceJson).toArray)),("truncated",toJson p.truncated)]
    let content := Json.mkObj [("type",toJson "text"),("text",toJson p.rendered)]
    Json.mkObj [("content",Json.arr #[content]),("isError",toJson false),("value",value),("meta",value)]

theorem caller_cancel_precedes_revocation (e : Fault) (h : e.caller = true) :
    interrupted e = some ⟨srAbortedCode,srAborted⟩ := by simp [interrupted,h]

/-- The fetch adapter receives the real header-bearing HTTP request. Compare its
    observations under two sends explicitly; authentication can affect replies. -/
structure Call where
  journal : Option Json
  finished : Option Finished
  deriving BEq

def call (o : MessageOptions) (query : String) (issued : Issued)
    (early recording saved late hasReject : Bool) (cap : Nat)
    (quote host : String → String) (wire : Http → Wire) : Call :=
  let sent := messageOut o query (.grant issued) early recording saved late
  ⟨sent.journal, sent.sent.map fun h =>
    finish (quote h.endpoint) host cap issued.target.kind hasReject (wire h)⟩

theorem key_substitution (o : MessageOptions) (query : String) (x y : Issued)
    (early recording saved late hasReject : Bool) (cap : Nat)
    (quote host : String → String) (wire₁ wire₂ : Http → Wire)
    (kind : x.target.kind = y.target.kind)
    (sameReply :
      (messageOut o query (.grant x) early recording saved late).sent.map wire₁ =
      (messageOut o query (.grant y) early recording saved late).sent.map wire₂) :
    call o query x early recording saved late hasReject cap quote host wire₁ =
    call o query y early recording saved late hasReject cap quote host wire₂ := by
  cases early <;> cases saved <;> cases late <;>
    simp [messageOut] at sameReply <;> simp [call,messageOut,kind]
  rw [sameReply]

theorem failure_envelope_ignores_cause (quoted : String) (host : String → String) (cap : Nat)
    (kind : String) (handler : Bool) (x y : Fault) (hx : x.caller = true) (hy : y.caller = true) :
    envelope (finish quoted host cap kind handler (.failedFetch x)).result =
    envelope (finish quoted host cap kind handler (.failedFetch y)).result := by
  simp [finish,caller_cancel_precedes_revocation _ hx,caller_cancel_precedes_revocation _ hy]

/-- A nonempty HTTP detail is public on the API-key branch. The endpoint
    guidance is appended after it, independent of the credential bytes. -/
theorem http_detail_visible (quoted : String) (host : String → String) (cap status : Nat)
    (detail : String) (h : detail.isEmpty = false) :
    (finish quoted host cap "api-key" false (.http status (.direct detail))).result =
      .failure (endpointFailure quoted (srHttp (toString status) ++ srDetail detail)) := by
  simp [finish,srReject,nonempty,Option.filter,h]

theorem visible_sources_bounded (host : String → String) (cap : Nat) (blocks : List Block) :
    (page host cap blocks).sources.length ≤ cap := by simp [page,renderPage]

end HarnessSecurity.SearchResult
