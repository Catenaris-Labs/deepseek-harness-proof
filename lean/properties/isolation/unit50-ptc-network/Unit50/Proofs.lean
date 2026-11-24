import Unit50.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit50

theorem admitted_resource_iff (socket resource : Bool) :
    routeRequest socket resource = .delivered ↔ socket = true ∧ resource = true := by
  cases socket <;> cases resource <;> decide

theorem forwarding_uses_only_configured_destination (cfg : Deployment) (socket seen : ProxyEndpoint)
    (path : String) :
    (resolveRoute cfg socket path).2 = some seen ↔
      socket = cfg.proxy ∧ path = cfg.resource ∧ seen = cfg.destination := by
  by_cases sock : socket = cfg.proxy <;> by_cases res : path = cfg.resource <;>
    simp [resolveRoute, routeRequest, sock, res, eq_comm]

theorem delivery_requires_both_hops (r : Route) : outcome r = .delivered ↔ r = .approvedProxy := by cases r <;> decide

theorem direct_not_delivered : outcome .direct ≠ .delivered := by decide

theorem unlisted_resource_not_delivered : outcome .otherProxyPath ≠ .delivered := by decide

/-- An allowed proxy socket and a listed resource are both required. -/
def sharedRefinement (socket : Bool) : Smh.FnRefinement
    (Model.checkedRoute socket) (routeRequest socket) where
  input := id
  output := fun r => match r with | none => .socketDenied | some false => .refused | some true => .delivered
  agrees := by
    intro x
    cases socket <;> cases x <;> rfl

theorem session_route_matches_proxy (s : Model.SessionState) (k : Model.CardOccurrence)
    (cfg : Deployment) (socket : ProxyEndpoint) (path : String) (target : ProxyEndpoint)
    (installed : s.services.route = some ⟨cfg.proxy,cfg.resource,cfg.destination⟩) :
    (Model.networkForward s k socket path).services.forwarded = s.services.forwarded ++ [(k,target)] ↔
      Model.liveOccurrence s k = true ∧ s.services.launch k = .command ∧
      Model.permitsEndpoint s.services.ports socket.address true socket.port = true ∧
      (resolveRoute cfg socket path).2 = some target := by
  rw [Model.forwarded_iff,forwarding_uses_only_configured_destination]
  simp [installed]

def sessionProxy (socket : ProxyEndpoint) (path : String) :
    Smh.Refinement (Model.sessionProtocol {} (fun cfg : Option Deployment =>
      .service (.policy [] (cfg.map fun d => ⟨d.proxy,d.resource,d.destination⟩))))
      (Model.currentValue (none : Option ProxyEndpoint)) where
  state s := s.services.route.bind (fun r => Model.proxyDestination r socket path)
  event cfg := some (cfg.bind (fun d => (resolveRoute d socket path).2))
  init := rfl
  step s cfg := by
    cases cfg with
    | none => rfl
    | some d =>
      by_cases sock : socket = d.proxy <;> by_cases resource : path = d.resource <;>
        simp [Model.sessionProtocol,Model.sessionStep,Model.serviceStep,Model.proxyDestination,
          Model.currentValue,resolveRoute,routeRequest,sock,resource]

theorem sessionProxyMixed (socket : ProxyEndpoint) (path : String) :
    Model.servicesSlice.Tracks ((sessionProxy socket path).state) :=
  Model.servicesSlice.tracks _ (fun _ => rfl)

private def sessionProxyDecoder (socket : ProxyEndpoint) (path : String) : Model.DecoderFor (sessionProxy socket path) where
  read
    | .service (.policy [] none) => some none
    | .service (.policy [] (some r)) => some (some ⟨r.proxy,r.destination,r.resource⟩)
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; cases x <;> simp <;> grind

def sessionProxyExecution (socket : ProxyEndpoint) (path : String) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution Model.servicesSlice (sessionProxy socket path) (sessionProxyDecoder socket path)) :=
  Model.protocolExecutionProjection Model.servicesSlice (sessionProxy socket path) (sessionProxyMixed socket path) (sessionProxyDecoder socket path)

theorem sessionProxyInHost (socket : ProxyEndpoint) (path : String) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionProxyExecution socket path)) :=
  Model.replayInHost _

end Unit50
