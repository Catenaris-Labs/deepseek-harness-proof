import «SecurityProgram.types»

namespace HarnessSecurity.PiOAuth

/-- URLSearchParams is observed in insertion order, before the fetch implementation
encodes it. The form array alternates name and value. -/
structure Outbound where
  endpoint : String
  verb : String
  headers : Array String
  form : Array String
  redirect : Option String
  deriving DecidableEq, Repr

def request (form : Array String) : Outbound :=
  ⟨Pure.piTokenEndpoint, Pure.piTokenMethod, Pure.piTokenHeaders, form, none⟩

-- ECMAScript WhiteSpace and LineTerminator, as used by String.prototype.trim.
private def whitespace (c : Char) : Bool :=
  let n := c.toNat
  [9,10,11,12,13,32,160,5760,8232,8233,8239,8287,12288,65279].contains n ||
    (8192 ≤ n && n ≤ 8202)

structure Stored where
  clientId : Option String
  refresh : String
  access : String
  scopes : List String
  expires : Float

def refresh (stored : Stored) : Option Outbound := do
  let id ← stored.clientId
  if id.toList.all whitespace then none
  else some (request (Pure.piRefreshForm id stored.refresh))

def exchange (id code verifier : String) : Outbound :=
  request (Pure.piCodeForm id code verifier)

theorem refresh_sent_iff (s : Stored) (out : Outbound) :
    refresh s = some out ↔ ∃ id, s.clientId = some id ∧ id.toList.all whitespace = false ∧
      (⟨"https://auth.openai.com/api/accounts/oauth/token", "POST",
        #["accept","application/json","content-type","application/x-www-form-urlencoded"],
        #["grant_type","refresh_token","client_id",id,"refresh_token",s.refresh,
          "resource","https://api.openai.com/v1"], none⟩ : Outbound) = out := by
  cases h : s.clientId with
  | none => simp [refresh,h]
  | some id =>
    cases spaces : id.toList.all whitespace <;> simp [refresh,h,request,Pure.piRefreshForm,
      Pure.piTokenMethod,Pure.piTokenHeaders,Pure.piTokenEndpoint]

theorem exchange_initial_request (id code verifier : String) :
    exchange id code verifier = ⟨"https://auth.openai.com/api/accounts/oauth/token","POST",
      #["accept","application/json","content-type","application/x-www-form-urlencoded"],
      #["grant_type","authorization_code","client_id",id,"code",code,"code_verifier",verifier,
        "redirect_uri","http://127.0.0.1:1455/auth/callback","resource","https://api.openai.com/v1"],none⟩ := by
  rfl

theorem refresh_old_access_private (s t : Stored) (id : s.clientId = t.clientId)
    (token : s.refresh = t.refresh) : refresh s = refresh t := by
  simp only [refresh,id,token]

end HarnessSecurity.PiOAuth
