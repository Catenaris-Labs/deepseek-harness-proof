import CordisInvoke
import ClientCallLayout
import «CordisClientCallProgram.types»

namespace HarnessSecurity.CordisClientCall
open Lean CordisGateway CordisInvoke GeneratedCordisGateway

/-- Read the two identities from the Client half object at the time the
    evaluator's host.call callback runs. Omission and explicit JS undefined
    share the default value null. Values denote their ordinary JSON wire view. -/
def fields (half : HostApproval.Load) (name payload : Option Json) : Json :=
  let values := ClientCallLayout.positional (some (.str half.plugin)) (some (.str half.runId)) name
    (some (payload.getD .null))
  Json.mkObj ((clientInvokeWires.zip values).filterMap fun (k,v) => v.map (k,·))

def body (half : HostApproval.Load) (name payload : Option Json) (rpcId : String) : Json :=
  ClientCallLayout.message Json.str Json.mkObj (.str rpcId) (.str (action .invoke))
    (ClientCallLayout.payloadOf Json.str Json.mkObj (fields half name payload))

/-- Parsed HTTP request after successful document-relative delivery to the
    stock API mount. Response status does not affect these request fields. -/
def request (half : HostApproval.Load) (name payload : Option Json) (rpcId : String) : HttpRouting.Request :=
  ⟨ClientCallLayout.channel ++ "/" ++ action .invoke,ClientCallLayout.verb,ClientCallLayout.media,
    some (body half name payload rpcId)⟩

theorem field_values (half : HostApproval.Load) (name payload : Option Json) :
    let data := fields half name payload
    (data.getObjVal? "pluginId").toOption = some (.str half.plugin) ∧
    (data.getObjVal? "pluginRunId").toOption = some (.str half.runId) ∧
    (data.getObjVal? "method").toOption = name ∧
    (data.getObjVal? "args").toOption = some (payload.getD .null) := by
  cases name <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem dispatched_fields (l : Login) (carrier : HttpRouting.Carrier) (s : Setup)
    (half : HostApproval.Load) (name payload : Option Json) (id : String) (peer : HttpRouting.Peer) (raw : Json)
    (received : HttpRouting.dispatch l.delivery carrier s.tables (request half name payload id) =
      some (.ordinary peer (action .invoke) raw)) : raw = fields half name payload := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,packet,env,packed,parsed,_,args⟩ :=
    (HttpRouting.dispatch_ordinary ..).mp received
  change some (body half name payload id) = some packet at packed
  cases packed
  change (if (Json.str "client-request" != toJson "client-request") = true then none
    else some ⟨action .invoke, ClientCallLayout.payloadOf Json.str Json.mkObj (fields half name payload)⟩) = some env at parsed
  split at parsed
  · contradiction
  cases parsed
  have found : HttpRouting.arguments (ClientCallLayout.payloadOf Json.str Json.mkObj (fields half name payload)) =
      some (fields half name payload) := by cases name <;> rfl
  rw [found] at args
  exact (Option.some.inj args).symm

/-- In a successful fixed-descriptor call, the owner invokes a handler from
    the selected Client half's own currently active Host run. -/
theorem handler_for_half (l : Login) (carrier : HttpRouting.Carrier) (s : Setup)
    (half : HostApproval.Load) (name payload : Option Json) (id : String) (typeId : Nat)
    (p : GatewayApply.Prepared) (reg : Registry) (c : Call)
    (selected : mounted s .invoke CordisJson.decode typeId)
    (entry : fromWeb l carrier s (request half name payload id) .invoke = some p)
    (called : fromPacket reg p = some c) :
    s.tables.role p.request.peer = "owner" ∧ c.plugin = half.plugin ∧ c.run = half.runId ∧
    name = some (.str c.methodName) ∧ CordisJson.decode (payload.getD .null) = some c.payload ∧
    CordisJson.Safe c.payload ∧ ∃ active, reg half.plugin = some (some active) ∧
      active.id = half.runId ∧ active.slots c.methodName = some c.wrapper := by
  obtain ⟨owner,_,⟨active,record,same,slot⟩,safe,peer,raw,input,route,plugin,runId,verb,arg,decoded⟩ :=
    web_handler_origin l carrier s _ typeId p reg c selected entry called
  have source := dispatched_fields l carrier s half name payload id peer raw route
  subst raw
  obtain ⟨hp,hr,hn,ha⟩ := field_values half name payload
  rw [hp] at plugin
  rw [hr] at runId
  rw [ha] at arg
  have pe : c.plugin = half.plugin := by simpa using plugin.symm
  have re : c.run = half.runId := by simpa using runId.symm
  exact ⟨owner,pe,re,hn.symm.trans verb,Option.some.inj arg ▸ decoded,safe,active,pe ▸ record,re ▸ same,slot⟩

/-- A handle to an earlier browser half may still exist. If its run has
    disappeared or been replaced, that handle cannot enter a Host handler. -/
theorem stale_half_no_call (l : Login) (carrier : HttpRouting.Carrier) (s : Setup)
    (half : HostApproval.Load) (name payload : Option Json) (id : String) (typeId : Nat)
    (reg : Registry) (selected : mounted s .invoke CordisJson.decode typeId)
    (stale : ∀ run, reg half.plugin = some (some run) → run.id ≠ half.runId) :
    (fromWeb l carrier s (request half name payload id) .invoke >>= fromPacket reg) = none := by
  cases entry : fromWeb l carrier s (request half name payload id) .invoke with
  | none => rfl
  | some p =>
    change fromPacket reg p = none
    cases h : fromPacket reg p with
    | none => rfl
    | some c =>
      obtain ⟨_,_,_,_,_,_,run,found,matchId,_⟩ := handler_for_half l carrier s half name payload id typeId p reg c selected entry h
      exact False.elim (stale run found matchId)

/-- State of one plugin's page record at the head of its promise queue.
    A different activation tears down the old record before the mount result. -/
def pageLoad (previous : Option String) (asked : String) (mounted : Bool) : Option String :=
  if previous.any (fun active => Pure.cbReuse active asked) then previous
  else if mounted then some asked else none

def pageRetract (previous : Option String) (asked : String) : Option String :=
  if Pure.cbSkipRetract previous.isSome (previous.getD "") asked then previous else none

theorem page_load_iff (previous : Option String) (asked seen : String) (mounted : Bool) :
    pageLoad previous asked mounted = some seen ↔ seen = asked ∧ (previous = some asked ∨ mounted = true) := by
  cases previous with
  | none => cases mounted <;> simp [pageLoad,eq_comm]
  | some active =>
    by_cases same : active = asked <;> cases mounted <;> simp [pageLoad,Pure.cbReuse,same,eq_comm] <;> grind

theorem retract_only_current (previous : Option String) (asked : String) :
    pageRetract previous asked = if previous = some asked then none else previous := by
  cases previous <;> simp [pageRetract,Pure.cbSkipRetract]

/-- Connect the approval and source read to a later HTTP handler. Only the
    identities read by the callback must agree across the intervening time.
    The registry for handler selection is the later, independent Host state. -/
theorem approved_handler (rows : String → Option HostApproval.BrowserRow) (busy : String → Bool)
    (approvalId : String) (future : Bool) (approval : HostApproval.Host) (a : HostApproval.Activation)
    (approved : (HostApproval.page rows busy approvalId future >>= HostApproval.host approval) = some a)
    (writes : List HostApproval.Definition) (defn : HostApproval.Definition)
    (chosen : HostApproval.definitionAt writes a.call.pkg = some defn)
    (prior : Option HostApproval.Running) (hasHost failed : Bool) (startedRun : HostApproval.Started)
    (started : HostApproval.startFresh a defn.id prior hasHost failed = some startedRun)
    (plugins : String → Option HostApproval.Installed) (atRead : HostApproval.Installed)
    (present : plugins a.call.plugin = some atRead) (current : atRead.run = some startedRun.toRunning)
    (loaded atCall : HostApproval.Load) (source : HostApproval.clientLoad plugins a.call.agent a.call.plugin startedRun.runId = some loaded)
    (pluginField : atCall.plugin = loaded.plugin) (runField : atCall.runId = loaded.runId)
    (l : Login) (carrier : HttpRouting.Carrier) (s : Setup) (name payload : Option Json) (rpcId : String)
    (typeId : Nat) (p : GatewayApply.Prepared) (reg : Registry) (c : Call)
    (mountedAtCall : mounted s .invoke CordisJson.decode typeId)
    (entry : fromWeb l carrier s (request atCall name payload rpcId) .invoke = some p)
    (called : fromPacket reg p = some c) :
    ∃ row ticket pkg active, rows approvalId = some row ∧ approval.requests approvalId = some ticket ∧
      atRead.packages row.pkg = some pkg ∧ pkg.code = some loaded.code ∧
      c.plugin = row.plugin ∧ c.run = ticket.runId ∧ s.tables.role p.request.peer = "owner" ∧
      reg row.plugin = some (some active) ∧ active.id = ticket.runId ∧ active.slots c.methodName = some c.wrapper ∧
      name = some (.str c.methodName) ∧ CordisJson.decode (payload.getD .null) = some c.payload := by
  obtain ⟨row,ticket,pkg,found,record,_,plugin,_,rid,hpkg,code,_⟩ :=
    HostApproval.approved_client_load rows busy approvalId future approval a approved writes defn chosen prior
      hasHost failed startedRun started plugins atRead present current loaded source
  obtain ⟨owner,cp,cr,verb,data,_,active,registered,live,slot⟩ :=
    handler_for_half l carrier s atCall name payload rpcId typeId p reg c mountedAtCall entry called
  exact ⟨row,ticket,pkg,active,found,record,hpkg,code,cp.trans (pluginField.trans plugin),
    cr.trans (runField.trans rid),owner,by simpa [pluginField,plugin] using registered,
    live.trans (runField.trans rid),slot,verb,data⟩

end HarnessSecurity.CordisClientCall
