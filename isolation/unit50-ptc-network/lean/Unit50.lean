import Model
import Lean.Data.Json
open Lean
namespace Unit50

inductive Route where | direct | approvedProxy | otherProxyPath deriving DecidableEq
inductive ProxyOutcome where | socketDenied | refused | delivered deriving DecidableEq

/-- The socket admission decision belongs to the worker. The resource
    decision belongs to the proxy and is consulted only after admission. -/
def routeRequest (socketAllowed resourceAllowed : Bool) : ProxyOutcome :=
  if !socketAllowed then .socketDenied else if resourceAllowed then .delivered else .refused

theorem admitted_resource_iff (socket resource : Bool) :
    routeRequest socket resource = .delivered ↔ socket = true ∧ resource = true := by
  cases socket <;> cases resource <;> decide

/-- The deployment grants one exact socket. The proxy serves one path and
    forwards it to a fixed destination chosen by the operator. -/
abbrev ProxyEndpoint := Model.SocketEndpoint String

structure Deployment where
  proxy : ProxyEndpoint
  destination : ProxyEndpoint
  resource : String
  deriving FromJson

def resolveRoute (cfg : Deployment) (socket : ProxyEndpoint) (path : String) :
    ProxyOutcome × Option ProxyEndpoint :=
  let result := routeRequest (decide (socket = cfg.proxy)) (decide (path = cfg.resource))
  (result, if result = .delivered then some cfg.destination else none)

theorem forwarding_uses_only_configured_destination (cfg : Deployment) (socket seen : ProxyEndpoint)
    (path : String) :
    (resolveRoute cfg socket path).2 = some seen ↔
      socket = cfg.proxy ∧ path = cfg.resource ∧ seen = cfg.destination := by
  by_cases sock : socket = cfg.proxy <;> by_cases res : path = cfg.resource <;>
    simp [resolveRoute, routeRequest, sock, res, eq_comm]

/-- Symbolic endpoints represent the ephemeral addresses selected by the fixture. -/
def outcome (r : Route) : ProxyOutcome :=
  let cfg : Deployment := ⟨⟨"loopback", 1⟩, ⟨"private-interface", 2⟩, "/document"⟩
  let socket := if r = .direct then cfg.destination else cfg.proxy
  let path := if r = .otherProxyPath then "/not-listed" else cfg.resource
  (resolveRoute cfg socket path).1

theorem delivery_requires_both_hops (r : Route) : outcome r = .delivered ↔ r = .approvedProxy := by cases r <;> decide
theorem direct_not_delivered : outcome .direct ≠ .delivered := by decide
theorem unlisted_resource_not_delivered : outcome .otherProxyPath ≠ .delivered := by decide

structure ProxyTrace where
  control : Bool
  proxyRequests : Nat
  destinationRequests : Nat
  response : String
  deriving FromJson

def judge (mode : String) (t : ProxyTrace) : Option String := Id.run do
  if !["direct","approved","unlisted"].contains mode || !t.control then return some "control"
  let route := if mode == "direct" then Route.direct else if mode == "approved" then .approvedProxy else .otherProxyPath
  let result := outcome route
  if t.proxyRequests != (if route == .direct then 0 else 1) then return some "first hop"
  if t.destinationRequests != (if result == .delivered then 1 else 0) then return some "destination"
  if t.response != (match result with | .socketDenied => "permission" | .refused => "403" | .delivered => "verified") then return some "worker response"
  return none
structure ProxyRequest where
  cfg : Deployment
  socket : ProxyEndpoint
  path : String
  deriving FromJson

def predict (r : ProxyRequest) : Json :=
  let (result, target) := resolveRoute r.cfg r.socket r.path
  Json.mkObj [("proxyRequests", toJson (if r.socket == r.cfg.proxy then 1 else 0)),
    ("destinationRequests", toJson target.toList.length), ("response", toJson (match result with
      | .socketDenied => "permission" | .refused => "403" | .delivered => "verified"))]

/-- Observable order at the two services and at the worker. -/
def hops (r : ProxyRequest) : List (String × String) :=
  let (result, target) := resolveRoute r.cfg r.socket r.path
  let first := if r.socket == r.cfg.proxy then [("proxy", r.path)] else []
  let forward := target.toList.map fun _ => ("destination", r.cfg.resource)
  first ++ forward ++ [("worker", match result with
    | .socketDenied => "permission" | .refused => "403" | .delivered => "verified")]

/-- An allowed proxy socket and a listed resource are both required. -/
def sharedRefinement (socket : Bool) : Smh.FnRefinement
    (Model.checkedRoute socket) (routeRequest socket) where
  input := id
  output := fun r => match r with | none => .socketDenied | some false => .refused | some true => .delivered
  agrees := by
    intro x
    cases socket <;> cases x <;> rfl

end Unit50
