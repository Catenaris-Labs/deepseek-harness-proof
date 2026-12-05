import GeneratedCordisGateway
import HostPanel
import PolicyWarnings

namespace HarnessSecurity.CordisGateway
open Lean GeneratedCordisGateway

/-- Successful policy availability requires a registered principal kind and a
    successful bindings read. The stock inventory describes explicit package
    registrations in the fixed Web profile. Additional registrations need a
    separate assumption or a different list. -/
def profile (kinds : List String) (t : HttpRouting.Tables) (x : HttpRouting.Access) : HttpRouting.Access :=
  {x with available := fun peer checked => kinds.contains (t.role peer) && x.available peer checked}

abbrev stock := PolicyWarningData.directlyMountedPolicyKinds

/-- Direct methods on the stock service keep their wire names and order when
    the gateway builds the descriptor from the decorated method. -/
def reflected (recursiveJson : CordisWire.Decode) (typeId : Nat) (op : Op) : GatewayApply.Definition :=
  let d := definition recursiveJson typeId op
  { d with
    params := d.params.map fun p => { p with mode := "src-json", acceptsUndefined := false, decode := fun j => some (some j) }
    lookup := fun p => if hasAgent op && p.wire == "agentId" then
      some { agentLookup typeId with mode := "src-json", decode := fun j => some j }
    else none }

theorem ordinary_gate (op : Op) (t : HttpRouting.Tables) (x : HttpRouting.Access)
    (peer : HttpRouting.Peer) (v : HttpRouting.Entries) (d : GatewayApply.Definition)
    (named : d.schema.action = action op) :
    GatewayApply.allowed t (profile stock t x) peer (GatewayApply.checked d (profile stock t x) v) = true ↔
      t.role peer = "owner" := by
  have ordinary : action op ≠ "remoteAccess/follow" := by cases op <;> decide
  simp [GatewayApply.allowed,GatewayApply.checked,Remote.gateway_iff,profile,stock,
    PolicyWarningData.directlyMountedPolicyKinds,named,ordinary]

/-- Strict and reflected descriptors share this admission rule whenever the
    selected descriptor names the requested operation. It runs before receiver
    and agent lookup, regardless of codec outcome or resource-reader result. -/
theorem body_owner (op : Op) (reg : DescriptorRegistry.State GatewayApply.Definition)
    (src : String → Option GatewayApply.Definition) (t : HttpRouting.Tables) (x : HttpRouting.Access)
    (r : GatewayApply.Request) (h : GatewayApply.Host) (out : GatewayApply.Prepared)
    (identity : ∀ d, DescriptorRegistry.resolve reg src r.endpoint = some d → d.schema.action = action op)
    (ran : GatewayApply.invocation reg src t (profile stock t x) r h false = some out) :
    t.role r.peer = "owner" ∧ x.liveAtPrepare r.peer = true ∧ out.request = r ∧
      ∃ d v, DescriptorRegistry.resolve reg src r.endpoint = some d ∧
        HttpRouting.validate d.schema r.raw = some v ∧ GatewayApply.prepare h ⟨r,d,v⟩ = some out := by
  obtain ⟨s,admitted,prepared,_⟩ := (GatewayApply.invocation_iff ..).mp ran
  obtain ⟨alive,d,v,selected,valid,gate,rfl⟩ := (GatewayApply.admit_iff ..).mp admitted
  exact ⟨(ordinary_gate op t x r.peer v d (identity d selected)).mp gate,alive,
    (GatewayApply.applied_arguments _ _ _ prepared).1,d,v,selected,valid,prepared⟩

theorem nonowner_before_lookup (op : Op) (reg : DescriptorRegistry.State GatewayApply.Definition)
    (src : String → Option GatewayApply.Definition) (t : HttpRouting.Tables) (x : HttpRouting.Access)
    (r : GatewayApply.Request) (nonowner : t.role r.peer ≠ "owner")
    (identity : ∀ d, DescriptorRegistry.resolve reg src r.endpoint = some d → d.schema.action = action op) :
    GatewayApply.admit reg src t (profile stock t x) r = none := by
  cases hs : GatewayApply.admit reg src t (profile stock t x) r with
  | none => rfl
  | some s =>
    obtain ⟨_,d,v,selected,_,gate,_⟩ := (GatewayApply.admit_iff ..).mp hs
    exact False.elim (nonowner ((ordinary_gate op t x r.peer v d (identity d selected)).mp gate))

structure Setup where
  reg : DescriptorRegistry.State GatewayApply.Definition
  source : String → Option GatewayApply.Definition
  tables : HttpRouting.Tables
  access : HttpRouting.Access
  host : GatewayApply.Host

def enter (setup : Setup) (op : Op) (peer : HttpRouting.Peer) (args : Json) :=
  GatewayApply.invocation setup.reg setup.source setup.tables (profile stock setup.tables setup.access)
    ⟨peer,action op,args⟩ setup.host false

def mounted (setup : Setup) (op : Op) (decodeJson : CordisWire.Decode) (typeId : Nat) :=
  DescriptorRegistry.resolve setup.reg setup.source (action op) = some (definition decodeJson typeId op)

theorem strict_entry (s : Setup) (op : Op) (decodeJson : CordisWire.Decode) (typeId : Nat)
    (peer : HttpRouting.Peer) (args : Json) (packet : GatewayApply.Prepared)
    (selected : mounted s op decodeJson typeId) (ran : enter s op peer args = some packet) :
    s.tables.role peer = "owner" ∧ s.access.liveAtPrepare peer = true ∧
      packet.request.peer = peer ∧ packet.service = "dynamicCordisRunner" ∧ packet.member = member op ∧
      ∃ values, HttpRouting.validate (definition decodeJson typeId op).schema args = some values ∧
        (params decodeJson op).mapM (GatewayApply.parameter s.host
          ⟨⟨peer,action op,args⟩,definition decodeJson typeId op,values⟩) = some packet.args := by
  unfold mounted at selected
  obtain ⟨role,alive,req,d,vs,hd,hv,hp⟩ := body_owner op s.reg s.source s.tables s.access
    ⟨peer,action op,args⟩ s.host packet (fun defn found => by rw [selected] at found; cases found; rfl) ran
  change DescriptorRegistry.resolve s.reg s.source (action op) = some d at hd
  rw [selected] at hd
  cases hd
  obtain ⟨_,_,_,_,_,arr,v,m,am,_,_,rfl⟩ := (GatewayApply.prepare_iff ..).mp hp
  exact ⟨role,alive,rfl,rfl,rfl,vs,hv,by simpa [GatewayApply.packet,definition,GatewayApply.Definition.schema] using am⟩

private theorem invoke_field_origin (s : Setup) (typeId : Nat) (peer : HttpRouting.Peer)
    (raw : Json) (p : GatewayApply.Prepared) (out : Json) (i : Nat) (name : String) (decoder : CordisWire.Decode)
    (atIndex : (stockDefinition typeId .invoke).params[i]? = some (CordisWire.parameter name "json" false decoder))
    (unique : ∀ q ∈ (stockDefinition typeId .invoke).params, q.wire = name →
      q = CordisWire.parameter name "json" false decoder)
    (selected : mounted s .invoke CordisJson.decode typeId)
    (entered : enter s .invoke peer raw = some p) (observed : p.args[i]? = some (.json out)) :
    s.tables.role peer = "owner" ∧ ∃ input, (raw.getObjVal? name).toOption = some input ∧ decoder input = some out := by
  let op := Op.invoke
  let r : GatewayApply.Request := ⟨peer,action op,raw⟩
  obtain ⟨role,_,_,d,values,desc,valid,prepared⟩ := body_owner op s.reg s.source s.tables s.access r
    s.host p (fun d h => by unfold mounted at selected; rw [selected] at h; cases h; rfl) entered
  change DescriptorRegistry.resolve s.reg s.source (action .invoke) = some d at desc
  unfold mounted at selected
  rw [selected] at desc
  cases desc
  let field := CordisWire.parameter name "json" false decoder
  obtain ⟨arg,got,slot⟩ := (GatewayApply.applied_arguments _ _ _ prepared).2.2.2.2.1 i field atIndex
  rw [observed] at slot
  cases slot
  have value : HttpRouting.valueAt values name = some (some out) := by
    cases h : HttpRouting.valueAt values name with
    | none => simp [GatewayApply.parameter,field,CordisWire.parameter,h] at got
    | some v =>
      cases v <;> simp [GatewayApply.parameter,field,CordisWire.parameter,h] at got
      simp [got]
  refine ⟨role,HttpRouting.strict_value_origin _ raw values name out decoder rfl ?_ valid value⟩
  intro q mem named
  rw [unique q mem named]
  exact ⟨rfl,rfl,fun _ => rfl⟩

/-- The fourth argument observed by the stock invoke body originates in the
    input's args field and satisfies the recursive wire property. -/
theorem invoke_payload_origin (s : Setup) (typeId : Nat) (peer : HttpRouting.Peer)
    (raw : Json) (p : GatewayApply.Prepared) (out : Json)
    (selected : mounted s .invoke CordisJson.decode typeId)
    (entered : enter s .invoke peer raw = some p) (observed : p.args[3]? = some (.json out)) :
    s.tables.role peer = "owner" ∧ CordisJson.Safe out ∧
      ∃ input, (raw.getObjVal? "args").toOption = some input ∧ CordisJson.decode input = some out := by
  obtain ⟨role,input,source,decoded⟩ := invoke_field_origin s typeId peer raw p out 3 "args"
    CordisJson.decode rfl (by
      intro q mem named
      simp only [stockDefinition,definition,params,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl <;> simp_all [CordisWire.parameter]) selected entered observed
  exact ⟨role,CordisJson.output_safe _ _ decoded,input,source,decoded⟩

/-- The three strings used for registry selection are unchanged from the three
    corresponding fields of this same RPC request. -/
theorem invoke_selector_origin (s : Setup) (typeId : Nat) (peer : HttpRouting.Peer)
    (raw : Json) (p : GatewayApply.Prepared) (name text : String) (i : Nat)
    (slot : (i = 0 ∧ name = "pluginId") ∨ (i = 1 ∧ name = "pluginRunId") ∨ (i = 2 ∧ name = "method"))
    (selected : mounted s .invoke CordisJson.decode typeId)
    (entered : enter s .invoke peer raw = some p) (observed : p.args[i]? = some (.json (.str text))) :
    (raw.getObjVal? name).toOption = some (.str text) := by
  obtain ⟨_,input,source,decoded⟩ := invoke_field_origin s typeId peer raw p (.str text) i name
    CordisWire.textValue (by rcases slot with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl)
    (by
      intro q mem named
      simp only [stockDefinition,definition,params,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases slot with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        rcases mem with rfl | rfl | rfl | rfl <;> simp_all [CordisWire.parameter])
    selected entered observed
  cases input with
  | str value =>
    have eq : value = text := by
      change some (.str value : Json) = some (.str text) at decoded
      simpa using decoded
    simpa [eq] using source
  | null | bool | num | arr | obj => contradiction

structure Login where
  existsRoute : Bool
  aborted : Bool
  destroyed : Bool
  trusted : Bool
  before : Bool
  afterCheck : Bool
  initial : HostAdmission.Lifetime
  post : HostAdmission.Lifetime
  browserRead : HostAdmission.CookieRead
  apiRead : HostAdmission.CookieRead
  browser : HttpRouting.Peer
  operators : String → Option HttpRouting.Peer
  peerDead : HttpRouting.Peer → Bool
  hostDead : HttpRouting.Peer → Bool

def Login.delivery (l : Login) :=
  HostAdmission.delivery l.existsRoute l.aborted l.destroyed (HostAdmission.authorize "required" l.trusted l.initial
    [HostAdmission.tokenFrame (HostAdmission.cookiesSelect l.browserRead l.apiRead l.browser l.operators)
      l.before l.afterCheck l.post l.peerDead] l.hostDead)

def fromWeb (l : Login) (carrier : HttpRouting.Carrier) (s : Setup) (http : HttpRouting.Request) (op : Op) := do
  let .ordinary peer ep raw ← HttpRouting.dispatch l.delivery carrier s.tables http | none
  guard (ep == action op)
  enter s op peer raw

theorem credential_to_service (l : Login) (carrier : HttpRouting.Carrier) (s : Setup)
    (http : HttpRouting.Request) (op : Op) (decodeJson : CordisWire.Decode) (typeId : Nat) (p : GatewayApply.Prepared)
    (selected : mounted s op decodeJson typeId) (ran : fromWeb l carrier s http op = some p) :
    s.tables.role p.request.peer = "owner" ∧ p.member = member op ∧ l.peerDead p.request.peer = false ∧
      ((∃ c, HostAdmission.valid l.browserRead c ∧ c.credential = .browser ∧ p.request.peer = l.browser) ∨
       ((¬ ∃ c, HostAdmission.valid l.browserRead c ∧ c.credential = .browser) ∧
        ∃ c id, HostAdmission.valid l.apiRead c ∧ c.credential = .api id ∧ l.operators id = some p.request.peer)) := by
  cases route : HttpRouting.dispatch l.delivery carrier s.tables http with
  | none => simp [fromWeb,route] at ran
  | some target =>
    cases target with
    | exact | reply => simp [fromWeb,route] at ran
    | ordinary peer ep raw =>
      by_cases matchOp : ep = action op <;> simp [fromWeb,route,matchOp] at ran
      obtain ⟨role,_,same,_,name,_⟩ := strict_entry s op decodeJson typeId peer raw p selected ran
      have delivered := ((HttpRouting.dispatch_ordinary ..).mp route).1
      obtain ⟨_,_,_,_,_,_,_,_,alive,_,cred⟩ := (HostAdmission.default_http_credential ..).mp delivered
      rw [same]
      refine ⟨role,name,alive,?_⟩
      rcases cred with ⟨⟨c,b,kind⟩,id⟩ | api
      · exact Or.inl ⟨c,b,kind,id⟩
      · exact Or.inr api

/-- Business observation after strict argument validation and Reflect.apply.
    This layer retains just the fields read by HostSettlement.answer. -/
def replyOf (j : Json) : Option HostSettlement.Reply := do
  let ok ← ((j.getObjVal? "ok").bind Json.getBool?).toOption
  let text (k : String) := ((j.getObjVal? k).bind Json.getStr?).toOption
  if ok then return .success (← text "pluginRunId")
  return .failure (← text "reason") (text "pluginRunId") (((j.getObjVal? "startedHere").bind Json.getBool?).toOption)

def settle (pending : String → Option HostApproval.Ticket) (runs : HostSettlement.Runs)
    (p : GatewayApply.Prepared) : Option HostSettlement.Claim := do
  let [.json (.str id),.json value] := p.args | none
  let r ← replyOf value
  HostSettlement.answer id (pending id) runs r

theorem web_success_commit (l : Login) (carrier : HttpRouting.Carrier) (s : Setup)
    (http : HttpRouting.Request) (decodeJson : CordisWire.Decode) (typeId : Nat) (p : GatewayApply.Prepared)
    (pending : String → Option HostApproval.Ticket) (runs : HostSettlement.Runs) (c : HostSettlement.Claim)
    (selected : mounted s .resolveRequestRun decodeJson typeId)
    (ran : fromWeb l carrier s http .resolveRequestRun = some p)
    (id runId : String) (v : Json) (args : p.args = [.json (.str id),.json v])
    (success : replyOf v = some (.success runId)) (got : settle pending runs p = some c) :
    s.tables.role p.request.peer = "owner" ∧ p.member = "resolveRequestRun" ∧
      ∃ t a, pending id = some t ∧ runs t.plugin = some a ∧ a.runId = runId ∧ c.effect = .commit a.pkg := by
  obtain ⟨role,name,_,_⟩ := credential_to_service l carrier s http _ decodeJson typeId p selected ran
  have done : HostSettlement.answer id (pending id) runs (.success runId) = some c := by simpa [settle,args,success] using got
  obtain ⟨t,a,ht,ha,hr,rfl⟩ := (HostSettlement.success_claim ..).mp done
  exact ⟨role,name,t,a,ht,ha,hr,rfl⟩

/-- A committed package can be traced back from the observed effect alone. -/
theorem committed_origin (l : Login) (carrier : HttpRouting.Carrier) (s : Setup)
    (http : HttpRouting.Request) (decodeJson : CordisWire.Decode) (typeId : Nat) (p : GatewayApply.Prepared)
    (pending : String → Option HostApproval.Ticket) (runs : HostSettlement.Runs) (c : HostSettlement.Claim)
    (selected : mounted s .resolveRequestRun decodeJson typeId)
    (ran : fromWeb l carrier s http .resolveRequestRun = some p)
    (got : settle pending runs p = some c) (pkg : String) (effect : c.effect = .commit pkg) :
    s.tables.role p.request.peer = "owner" ∧ ∃ (id : String) (v : Json) (a : HostSettlement.Active), p.args = [.json (.str id),.json v] ∧
      replyOf v = some (.success a.runId) ∧ pending id = some c.ticket ∧
      runs c.ticket.plugin = some a ∧ a.pkg = pkg := by
  obtain ⟨role,_,_,_⟩ := credential_to_service l carrier s http _ decodeJson typeId p selected ran
  refine ⟨role,?_⟩
  unfold settle at got
  split at got
  next id v args =>
    obtain ⟨reply,parsed,answered⟩ := Option.bind_eq_some_iff.mp got
    cases reply with
    | success runId =>
      obtain ⟨t,a,ht,ha,hr,rfl⟩ := (HostSettlement.success_claim ..).mp answered
      exact ⟨id,v,a,args,hr ▸ parsed,ht,ha,HostSettlement.Change.commit.inj effect⟩
    | failure reason rid started =>
      unfold HostSettlement.answer at answered
      obtain ⟨t,_,rest⟩ := Option.bind_eq_some_iff.mp answered
      obtain ⟨_,_,claim⟩ := Option.bind_eq_some_iff.mp rest
      cases claim
      cases active : runs t.plugin <;> simp [HostSettlement.change,active] at effect
      split at effect <;> contradiction
  next => contradiction

end HarnessSecurity.CordisGateway
