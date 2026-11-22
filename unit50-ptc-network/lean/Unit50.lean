import Lean.Data.Json
open Lean
namespace Unit50

inductive Route where | direct | approvedProxy | otherProxyPath deriving DecidableEq
inductive Outcome where | socketDenied | refused | delivered deriving DecidableEq

/-- Deployment accepts a single loopback proxy socket and a single fixed upstream resource. -/
def outcome : Route → Outcome
  | .direct => .socketDenied
  | .approvedProxy => .delivered
  | .otherProxyPath => .refused

theorem delivery_requires_both_hops (r : Route) : outcome r = .delivered ↔ r = .approvedProxy := by cases r <;> decide
theorem direct_not_delivered : outcome .direct ≠ .delivered := by decide
theorem unlisted_resource_not_delivered : outcome .otherProxyPath ≠ .delivered := by decide

structure Trace where
  control : Bool
  proxyRequests : Nat
  destinationRequests : Nat
  response : String
  deriving FromJson

def judge (mode : String) (t : Trace) : Option String := Id.run do
  if !["direct","approved","unlisted"].contains mode || !t.control then return some "control"
  let route := if mode == "direct" then Route.direct else if mode == "approved" then .approvedProxy else .otherProxyPath
  let result := outcome route
  if t.proxyRequests != (if route == .direct then 0 else 1) then return some "first hop"
  if t.destinationRequests != (if result == .delivered then 1 else 0) then return some "destination"
  if t.response != (match result with | .socketDenied => "permission" | .refused => "403" | .delivered => "verified") then return some "worker response"
  return none
end Unit50
