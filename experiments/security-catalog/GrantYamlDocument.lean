import GrantYaml

namespace HarnessSecurity.GrantYamlDocument
open Pure GrantYaml SignInExchange

/-- Default block layout when the local store created the device key first,
    followed by its first login. These strings also check kind, version, issuer
    and key placement when recognizing the file. -/
def beforeDevice := yamlBeforeDevice aiDeviceKey
def beforeToken := yamlBeforeToken signInKey
def afterToken := yamlAfterToken AccountRoute.platform

def document (typed : String → Bool) (device token : String) :=
  beforeDevice ++ device ++ "\n" ++ beforeToken ++ scalarText typed false 8 (some 7) token ++ afterToken

private def strip : List Char → List Char → Option (List Char)
  | [], rest => some rest
  | _ :: _, [] => none
  | c :: cs, x :: xs => if c = x then strip cs xs else none

private theorem strip_append (xs tail : List Char) : strip xs (xs ++ tail) = some tail := by
  induction xs with
  | nil => rfl
  | cons c cs ih => simpa [strip] using ih

private def line : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs => if c = '\n' then some ([],cs) else do
      let (front,rest) ← line cs
      return (c::front,rest)

private theorem line_append (xs rest : List Char) (ok : '\n' ∉ xs) :
    line (xs ++ '\n' :: rest) = some (xs,rest) := by
  induction xs with
  | nil => simp [line]
  | cons c cs ih =>
    simp at ok
    simp [line,Ne.symm ok.1,ih ok.2]

def detect (raw : String) : Style :=
  match raw.toList.head? with
  | some '"' => .double | some '\'' => .single | _ => .plain

private theorem detected (typed : String → Bool) (flow : Bool) (marks : Nat → Bool) (ind : Nat) (token : String) :
    let sty := choose typed flow token
    detect (render sty marks ind token) = sty := by
  dsimp only [choose]
  split
  · split <;> simp [detect,render]
  · rename_i h
    have noIndicator : yamlLeadingIndicator (token.toList.headD ' ').toNat = false := by simp at h ⊢; tauto
    cases hc : token.toList with
    | nil => simp [detect,render,hc]
    | cons c cs =>
      have dq : c ≠ '"' := by intro eq; subst c; simp [hc,yamlLeadingIndicator,Char.toNat] at noIndicator
      have sq : c ≠ '\'' := by intro eq; subst c; simp [hc,yamlLeadingIndicator,Char.toNat] at noIndicator
      simp [detect,render,hc]
      split <;> simp_all

/-- A recognizer for the fresh credentials layout. It reads the device line
    from the supplied text and obtains the entire scalar span, including
    continuation lines, directly from that text. -/
def readDocument (typed : String → Bool) (text : String) : Option (String × String) := do
  let tail ← strip beforeDevice.toList text.toList
  let (id,body) ← line tail
  let field ← strip beforeToken.toList body
  let reversed ← strip afterToken.toList.reverse field.reverse
  let raw := String.ofList reversed.reverse
  return (String.ofList id, ← decode typed (detect raw) raw)

theorem document_roundtrip (typed : String → Bool) (device token : String)
    (oneLine : '\n' ∉ device.toList) (ok : tokenOK token = true) :
    readDocument typed (document typed device token) = some (device,token) := by
  unfold readDocument document
  simp only [String.toList_append,List.append_assoc,strip_append]
  change (do
    let (id,body) ← line (device.toList ++ '\n' :: (beforeToken.toList ++
      (scalarText typed false 8 (some 7) token).toList ++ afterToken.toList))
    let field ← strip beforeToken.toList body
    let rev ← strip afterToken.toList.reverse field.reverse
    let raw := String.ofList rev.reverse
    return (String.ofList id, ← decode typed (detect raw) raw)) = _
  simp only [line_append _ _ oneLine,List.append_assoc,Bind.bind,Option.bind,strip_append,
    List.reverse_append,List.reverse_reverse,String.ofList_toList]
  rw [show detect (scalarText typed false 8 (some 7) token) = choose typed false token from detected ..]
  simp [emitted_token _ _ _ _ _ ok]

/-- Read a valid device-only document after the account record is removed. -/
def readDeviceOnly (text : String) : Option String := do
  let tail ← strip beforeDevice.toList text.toList
  let (id, body) ← line tail
  if body.isEmpty then return String.ofList id else none

theorem device_only_parse (d : String) (hd : '\n' ∉ d.toList) :
    let text := beforeDevice ++ d ++ "\n"
    readDeviceOnly text = some d ∧ readDocument defaultTag text = none := by
  intro text
  have tail : strip beforeDevice.toList text.toList = some (d.toList ++ ['\n']) := by
    simp [text, List.append_assoc, strip_append]
  have device := line_append d.toList [] hd
  simp [readDeviceOnly, readDocument, tail, device, beforeToken, yamlBeforeToken, strip]

theorem file_determines_grant (typed : String → Bool) (d e a b : String)
    (hd : '\n' ∉ d.toList) (he : '\n' ∉ e.toList) (ha : tokenOK a = true) (hb : tokenOK b = true)
    (same : document typed d a = document typed e b) : d = e ∧ a = b := by
  have value := document_roundtrip typed d a hd ha
  rw [same,document_roundtrip typed e b he hb] at value
  exact Prod.mk.inj (Option.some.inj value.symm)

/-- AccountRoute uses the grant validated on this read and the operation's
    own readiness gate, including the deletion gate for logout. -/
def accountRequest (typed : String → Bool) (file : String) (op : AccountRoute.Op)
    (args : AccountRoute.Arguments) (ready : Bool) : Option (AccountRoute.Request × String) := do
  let (_,token) ← readDocument typed file
  let r ← AccountRoute.send op args (AccountRoute.stored ⟨recGrantTag,some 1,some token,some AccountRoute.platform⟩) ready
  return (r, ← SignInAccountUse.nativeHeader r.credential.2)

theorem fresh_account_request (typed : String → Bool) (device token : String)
    (oneLine : '\n' ∉ device.toList) (ok : tokenOK token = true) (op : AccountRoute.Op)
    (args : AccountRoute.Arguments) :
    accountRequest typed (document typed device token) op args true =
      some (AccountRoute.build op args token,token) := by
  have live : token.isEmpty = false := by simp [tokenOK] at ok; simpa using ok.1
  have chooseGrant : AccountRoute.selectGrant
      (AccountRoute.stored ⟨recGrantTag,some 1,some token,some AccountRoute.platform⟩) =
      some ⟨AccountRoute.platform,token⟩ := (AccountRoute.fields_iff ..).mpr ⟨rfl,rfl,rfl,live,rfl,rfl⟩
  simp [accountRequest,document_roundtrip _ _ _ oneLine ok,AccountRoute.send,chooseGrant,AccountRoute.build,
    (SignInAccountUse.runtime_header_exact _ ok).1]

/-- Specialize the generic local-write model to this successful stock
    rendering. Confirmation now entails publication of these very bytes and a
    subsequent first eligible account call uses the token decoded from them. -/
theorem confirmed_fresh_use (x : Exchange) (token device parent file : String)
    (oneLine : '\n' ∉ device.toList) (platformIssuer : x.origin = AccountRoute.platform)
    (prior : Option (CredentialRecordFile.Stored 1)) (ctx : SecretFile.Context) (host : SecretFile.Host)
    (op : AccountRoute.Op) (args : AccountRoute.Arguments) :
    let text := document defaultTag device token
    let rendered := {ctx with rendered := some text}
    finish (withLocalStore x token prior parent file rendered host) token = .confirmed →
      (SecretFile.replace .record parent file text host).finish = .published ∧
      accountRequest defaultTag text op args true = some (AccountRoute.build op args token,token) ∧
      (AccountRoute.build op args token).route.origin = AccountRoute.recipient op ∧
      (AccountRoute.build op args token).credential = ("x-dsh-auth-token",token) ∧
      x.origin = AccountRoute.platform := by
  intro text rendered done_
  obtain ⟨allowed,_,_,_,sent,bytes,published⟩ := (local_confirmed_iff ..).mp done_
  have eq : sent = text := Option.some.inj bytes.symm
  have valid : tokenOK token = true := by simp [reachedCommit] at allowed; tauto
  have dest := AccountRoute.destination_and_header op args token
  exact ⟨eq ▸ published,fresh_account_request _ _ _ oneLine valid _ _,dest.1,dest.2.1,platformIssuer⟩

end HarnessSecurity.GrantYamlDocument
