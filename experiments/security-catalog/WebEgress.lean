import Authorization
import WebRequestData

namespace HarnessSecurity.WebEgress
open Lean Authorization

structure MessageOptions where
  base : String
  route : String
  reference : String
  model : String
  version : String
  tokens : Nat
  uses : Nat

structure Http where
  endpoint : String
  verb : String
  redirect : String
  headers : Json
  body : Json
  deriving BEq

structure Observed where
  journal : Option Json := none
  sent : Option Http := none
  deriving BEq

private def headerValues (h : Headers) := h.map (fun (n,v) => (n,toJson v))

/-- Stock provider without a literal key override. The search connection for
the API key is deliberately the provider's own settings snapshot. -/
def messageRequest (o : MessageOptions) : Request :=
  ⟨.absolute (Pure.searchEndpoint o.base),Pure.searchBilling (o.route == "account"),
   o.route,Pure.searchAccepts,Pure.searchHeaders.toList⟩

def messageConnection (o : MessageOptions) (account : Option Connection) (kind : String) :=
  if kind = "api-key" then some ⟨o.base,o.reference⟩ else account

def payload (o : MessageOptions) (query : String) := WebRequestData.body o.model query o.tokens o.uses

/-- Cancellation is sampled on either side of recordRequest. recordOK models
a normally returning recorder; its internal side effects on failure are external. -/
def messageOut (o : MessageOptions) (query : String) (g : Authorization.Reply Issued)
    (abortBefore hasSession recordOK abortAfter : Bool) : Observed :=
  match g with
  | .grant issued =>
    if abortBefore then {} else
      let ep := Pure.searchEndpoint o.base
      let body := payload o query
      let journal := if hasSession && recordOK then some (WebRequestData.record ep o.version body) else none
      let send := if !recordOK || abortAfter then none else
        some ⟨ep,Pure.webMessagesMethod,Pure.searchRedirect,
          WebRequestData.messagesHeaders (headerValues issued.headers) o.version,body⟩
      ⟨journal,send⟩
  | _ => {}

def messages (parse : String → Option Url) (account : Option Connection) (o : MessageOptions) (s : Stores)
    (query : String) (early recording saved late : Bool) :=
  messageOut o query (authorize parse (messageConnection o account) (messageRequest o) s).outcome early recording saved late

theorem messages_receiver (parse : String → Option Url) (account : Option Connection) (o : MessageOptions)
    (s : Stores) (query : String) (early recording saved late : Bool) (http : Http)
    (sent : (messages parse account o s query early recording saved late).sent = some http) :
    ∃ g c base target,
      (authorize parse (messageConnection o account) (messageRequest o) s).outcome = .grant g ∧
      messageConnection o account g.target.kind = some c ∧ parse c.base = some base ∧ parse http.endpoint = some target ∧
      target.origin = base.origin ∧ target.username = "" ∧ target.password = "" ∧
      http.endpoint = g.target.endpoint ∧ http.redirect = "error" ∧ http.verb = "POST" ∧
      http.headers = WebRequestData.messagesHeaders (headerValues g.headers) o.version := by
  unfold messages at sent
  cases h : (authorize parse (messageConnection o account) (messageRequest o) s).outcome with
  | absent | failed => simp [h,messageOut] at sent
  | grant g =>
    obtain ⟨_,_,ep,c,base,u,con,bc,uc,origin,_,user,pw⟩ := absolute_release _ _ _ _ _ rfl _ h
    cases early <;> cases saved <;> cases late <;> simp [h,messageOut] at sent
    subst http
    exact ⟨g,c,base,u,rfl,con,bc,uc,origin,user,pw,ep.symm,rfl,rfl,rfl⟩

/-- Payload confidentiality for the successful authorization branch. Readiness,
failures and caller-provided query text are intentionally visible inputs. -/
theorem messages_log_and_body_private (o : MessageOptions) (query : String) (x y : Issued)
    (early recording saved late : Bool) :
    (messageOut o query (.grant x) early recording saved late).journal =
      (messageOut o query (.grant y) early recording saved late).journal ∧
    (messageOut o query (.grant x) early recording saved late).sent.map Http.body =
      (messageOut o query (.grant y) early recording saved late).sent.map Http.body := by
  cases early <;> cases saved <;> cases late <;> simp [messageOut]

inductive Capability | search | fetch deriving DecidableEq
def toolsPath : Capability → String | .search => Pure.searchToolsPath | .fetch => Pure.fetchToolsPath
def apiRequest (cap : Capability) (billing route : String) : Request :=
  ⟨.path (toolsPath cap),billing,route,#["account","api-key"],["authorization"]⟩

/-- Default path under the selected deployment. The model observes the accepted
send boundary after waitToSend, cancellation checks and recordRequest. -/
def apiOut (grant : Authorization.Reply Issued) (ready : Bool) (body : Json) (extra : List (String × Json)) : Option Http :=
  match grant with
  | .grant g => if ready then some ⟨g.target.endpoint,Pure.webApiMethod,Pure.webApiRedirect,
      WebRequestData.apiHeaders (headerValues g.headers) extra,body⟩ else none
  | _ => none

theorem tools_receiver (parse : String → Option Url) (connections : String → Option Connection)
    (cap : Capability) (route billing : String) (s : Stores) (ready : Bool) (data : Json) (extra : List (String × Json))
    (http : Http) (sent : apiOut (authorize parse connections (apiRequest cap billing route) s).outcome ready data extra = some http) :
    ∃ g c u, (authorize parse connections (apiRequest cap billing route) s).outcome = .grant g ∧
      connections g.target.kind = some c ∧ parse c.base = some u ∧ http.endpoint = u.origin ++ toolsPath cap ∧
      http.verb = "POST" ∧ http.redirect = "error" ∧ http.body = data ∧
      http.headers = WebRequestData.apiHeaders (headerValues g.headers) extra := by
  cases h : (authorize parse connections (apiRequest cap billing route) s).outcome with
  | absent | failed => simp [h,apiOut] at sent
  | grant g =>
    obtain ⟨_,c,u,con,parsed,ep,_⟩ := path_release _ _ _ _ _ rfl _ h
    cases ready <;> simp [h,apiOut] at sent
    subst http
    exact ⟨g,c,u,rfl,con,parsed,ep,rfl,rfl,rfl,rfl⟩

end HarnessSecurity.WebEgress
