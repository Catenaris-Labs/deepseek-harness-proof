import Inference
import «FilesProgram.types»

namespace HarnessSecurity.FilesTransport
open Authorization ModelListing Pure Lean

private def nibble (b : Nat) := Char.ofNat (if b < 10 then b+48 else b+55)

private def encodedByte (query : Bool) (byte : UInt8) : List Char :=
  let b := byte.toNat
  let c := Char.ofNat b
  let keep := (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) ||
    (if query then "*-._" else "!'()*-._~").toList.contains c
  if keep then [c] else if query && b == 32 then ['+'] else ['%',nibble (b/16),nibble (b%16)]

def encode (query : Bool) (s : String) : String :=
  String.ofList (s.toUTF8.data.toList.flatMap (encodedByte query))

private def httpSpace (c : Char) := [9,10,13,32].contains c.toNat

/-- Fetch Headers.set on the fixed ASCII credential names. Web IDL ByteString
rejects non-byte input before normalization; the trimmed value may be empty. -/
def headerValue (s : String) : Option String := do
  guard (s.toList.all (fun c => c.toNat ≤ 255))
  let bytes := ((s.toList.dropWhile httpSpace).reverse.dropWhile httpSpace).reverse
  guard (bytes.all (fun c => ![0,10,13].contains c.toNat))
  return String.ofList bytes

def normalized (headers : Authorization.Headers) : Option Authorization.Headers :=
  headers.mapM fun (name,value) => do return (name,← headerValue value)

def headerObject (credentials : Authorization.Headers) : Json :=
  Json.mkObj (([(catalogAgentKey,catalogAgent)] ++ credentials ++
    [(filesVersionKey,filesVersion),(filesBetaKey,filesBeta)]).map (fun (n,v) => (n,toJson v)))

inductive Media | png | jpeg | webp | gif deriving DecidableEq

def mime : Media → String
  | .png => "image/png" | .jpeg => "image/jpeg" | .webp => "image/webp" | .gif => "image/gif"

structure Upload where
  bytes : Array UInt8
  media : Media
  filename : String
  /-- none covers JS Number inputs failing Number.isSafeInteger, including NaN. -/
  expiry : Option Int

/-- Cursors and filenames are Web IDL scalar strings; the optional limit is the
result of JavaScript String(number). A missing fileId represents URIError on
an ill-formed JavaScript string. -/
inductive Operation
  | upload (image : Upload)
  | list (after limit : Option String)
  | retrieve (fileId : Option String)
  | delete (fileId : Option String)

def verb : Operation → String
  | .upload _ => fileuploadMethod | .list .. => filelistMethod
  | .retrieve _ => fileretrieveMethod | .delete _ => filedeleteMethod

def queryString (after limit : Option String) :=
  String.intercalate "&" ((after.toList.map (fun s => "after_id=" ++ encode true s)) ++
    limit.toList.map (fun s => "limit=" ++ encode true s))

/-- Logical FormData entries before platform-specific multipart serialization. -/
def uploadForm (u : Upload) (expiry : Int) : Json :=
  toJson [toJson [fileAnchorKey,fileAnchor],toJson [fileSecondsKey,toString expiry],
    toJson [toJson filePart,toJson u.filename,toJson (mime u.media),toJson (u.bytes.map UInt8.toNat)]]

def resource : Operation → Option (String × Json)
  | .upload u => do
    let seconds ← u.expiry
    guard (fileEligible u.bytes.size seconds true)
    return (fileuploadPath,uploadForm u seconds)
  | .list after limit => some (filelistPath ++ queryString after limit,.null)
  | .retrieve id => id.map fun s => (fileretrievePath ++ encode false s,.null)
  | .delete id => id.map fun s => (filedeletePath ++ encode false s,.null)

structure Packet where
  url : String
  httpMethod : String
  redirect : String
  headers : Json
  body : Json
  deriving BEq

def prepare (headers : Authorization.Headers) (op : Operation) : Option Packet := do
  let (path,body) ← resource op
  let creds ← normalized headers
  return ⟨inferenceApiRoot ++ path,verb op,filesRedirect,headerObject creds,body⟩

def dispatch (grant : Authorization.Reply Issued) (op : Operation) : Option Packet :=
  match grant with | .grant g => prepare g.headers op | _ => none

private theorem prepared_iff (headers : Authorization.Headers) (op : Operation) (p : Packet) :
    prepare headers op = some p ↔ ∃ path body creds, resource op = some (path,body) ∧
      normalized headers = some creds ∧ p = ⟨inferenceApiRoot ++ path,verb op,filesRedirect,headerObject creds,body⟩ := by
  cases h : resource op with
  | none => simp [prepare,h]
  | some v => cases v; cases n : normalized headers <;> simp [prepare,h,n,eq_comm]

private theorem files_prefix (op : Operation) (path : String) (body : Json)
    (ok : resource op = some (path,body)) : ∃ suffix, path = "/files" ++ suffix := by
  cases op with
  | list a l =>
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj ok)
    exact ⟨"?" ++ queryString a l, by simp [filelistPath,← String.append_assoc]⟩
  | retrieve id | delete id =>
    cases id with
    | none => simp [resource] at ok
    | some id =>
      obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj ok)
      exact ⟨"/" ++ encode false id, by simp [fileretrievePath,filedeletePath,← String.append_assoc]⟩
  | upload u =>
    cases e : u.expiry with
    | none => simp [resource,e] at ok
    | some seconds =>
      cases yes : fileEligible u.bytes.size seconds true <;> simp [resource,e,yes] at ok
      exact ⟨"",by simp [← ok.1,fileuploadPath]⟩

theorem issued_request (route : Route) (parse : String → Option Url) (reference : String) (s : Stores)
    (op : Operation) (p : Packet) (sent : dispatch (Inference.stockGrant route parse reference s).outcome op = some p) :
    ∃ g path body credentials suffix, (Inference.stockGrant route parse reference s).outcome = .grant g ∧
      g.target.kind = kind route ∧ g.target.endpoint = "https://api.deepseek.com/anthropic" ∧
      resource op = some (path,body) ∧ normalized g.headers = some credentials ∧
      p.headers = headerObject credentials ∧ p.body = body ∧ p.httpMethod = verb op ∧
      p.url = "https://api.deepseek.com/anthropic/v1/files" ++ suffix ∧ p.redirect = "error" := by
  cases hit : (Inference.stockGrant route parse reference s).outcome with
  | absent | failed _ => simp [dispatch,hit] at sent
  | grant g =>
    obtain ⟨path,body,creds,rs,hs,rfl⟩ := (prepared_iff ..).mp (by simpa [dispatch,hit] using sent)
    obtain ⟨suffix,eq⟩ := files_prefix _ _ _ rs
    obtain ⟨_,allowed,ep,_⟩ := absolute_release parse (fun _ => some (⟨inferenceBase,reference⟩ : Connection))
      (requestAt route inferenceBase) s inferenceBase rfl g hit
    have tag : g.target.kind = kind route := by
      cases route <;> simpa [requestAt,kind,catalogKeyAccepts,catalogAccountAccepts,catalogKeyKind,catalogAccountKind] using allowed
    exact ⟨g,path,body,creds,suffix,rfl,tag,ep,rs,hs,rfl,rfl,rfl,by rw [eq]; simp [inferenceApiRoot,← String.append_assoc],rfl⟩

/-- Authority extraction for the already-serialized absolute HTTPS URLs produced
by this client. The slash ending the constant authority precedes every input. -/
def httpsAuthority : List Char → Option (List Char)
  | 'h' :: 't' :: 't' :: 'p' :: 's' :: ':' :: '/' :: '/' :: rest =>
    some (rest.takeWhile (fun c => !['/', '?', '#', '\\'].contains c))
  | _ => none

theorem only_default_recipient (route : Route) (parse : String → Option Url) (reference : String)
    (s : Stores) (op : Operation) (p : Packet)
    (sent : dispatch (Inference.stockGrant route parse reference s).outcome op = some p) :
    httpsAuthority p.url.toList = some "api.deepseek.com".toList ∧
    ∀ status location, ModelListing.redirectStep p.redirect status location = some [] := by
  obtain ⟨_,_,_,_,suffix,_,_,_,_,_,_,_,_,url,redir⟩ := issued_request _ _ _ _ _ _ sent
  constructor
  · rw [url,String.toList_append]
    rfl
  · intro status location
    rw [redir]
    simp [ModelListing.redirectStep]

theorem authorized_key_header (parse : String → Option Url) (reference : String) (s : Stores) (op : Operation)
    (p : Packet) (sent : dispatch (Inference.stockGrant .key parse reference s).outcome op = some p) :
    ∃ key wire, s.key reference = .grant key ∧ validKey key = true ∧ headerValue key = some wire ∧
      p.headers = headerObject [("x-api-key",wire)] := by
  obtain ⟨g,_,_,creds,_,hit,_,_,_,norm,hdr,_⟩ := issued_request _ _ _ _ _ _ sent
  obtain ⟨key,read,valid,eq⟩ := key_header_from_storeAt parse inferenceBase ⟨inferenceBase,reference⟩ s g hit
  cases h : headerValue key <;> simp_all [normalized]

theorem authorized_account_header (parse : String → Option Url) (reference : String) (s : Stores) (op : Operation)
    (p : Packet) (sent : dispatch (Inference.stockGrant .account parse reference s).outcome op = some p) :
    ∃ token wire, s.account.record = .grant token ∧
      authIssuerDenied s.account.inference token.issuer.hostname token.issuer.origin s.account.platform = false ∧
      headerValue token.token = some wire ∧ p.headers = headerObject [("x-dsh-auth-token",wire)] := by
  obtain ⟨g,_,_,creds,_,hit,_,_,_,norm,hdr,_⟩ := issued_request _ _ _ _ _ _ sent
  obtain ⟨t,_,read,_,_,_,_,_,issuer,eq⟩ := account_header_from_storeAt parse inferenceBase ⟨inferenceBase,reference⟩ s g hit
  cases h : headerValue t.token <;> simp_all [normalized]

theorem public_request_independent (a b : Authorization.Headers) (op : Operation) (p q : Packet)
    (left : prepare a op = some p) (right : prepare b op = some q) :
    p.url = q.url ∧ p.httpMethod = q.httpMethod ∧ p.body = q.body ∧ p.redirect = q.redirect := by
  obtain ⟨_,_,_,ha,_,rfl⟩ := (prepared_iff ..).mp left
  obtain ⟨_,_,_,hb,_,rfl⟩ := (prepared_iff ..).mp right
  rw [ha] at hb
  cases hb
  exact ⟨rfl,rfl,rfl,rfl⟩

def publicView (p : Packet) := (p.url,p.httpMethod,p.redirect,p.body)

/-- Includes the decision to send. Equivalent validity is needed because
Headers.set can reject a malformed credential before fetch. -/
theorem public_observation (a b : Authorization.Headers) (op : Operation)
    (sameValidity : (normalized a).isSome = (normalized b).isSome) :
    (prepare a op).map publicView = (prepare b op).map publicView := by
  cases r : resource op with
  | none => simp [prepare,r]
  | some pair =>
    cases pair
    cases x : normalized a <;> cases y : normalized b <;> simp_all [prepare,publicView]

theorem upload_admission (bytes : Nat) (seconds : Int) (safe : Bool) :
    fileEligible bytes seconds safe = true ↔ bytes ≤ 134217728 ∧ safe = true ∧
      3600 ≤ seconds ∧ seconds ≤ 2592000 := by simp [fileEligible]

end HarnessSecurity.FilesTransport
