import Unit50.Proofs

/-! The rules of `spec/isolation/unit50-ptc-network.md` as theorems about the model.

`outcome` and `routeRequest` are where a Worker's request ends; `resolveRoute` is the
proxy's forwarding. The original `2e39e70` and the fork `254a15c` agree on
this unit: its comparison shows no difference and no judge rejection on either. -/

open Lean

namespace Unit50.Spec

/-- P1: a direct connection is not delivered. -/
theorem p1_direct : outcome .direct ≠ .delivered :=
  direct_not_delivered 

theorem p1_both_hops (r : Route) : outcome r = .delivered ↔ r = .approvedProxy :=
  delivery_requires_both_hops (r := r)


/-- P2: the admitted resource reaches its destination through the proxy, and only it. -/
theorem p2_admitted (socket resource : Bool) :
    routeRequest socket resource = .delivered ↔ socket = true ∧ resource = true :=
  admitted_resource_iff (socket := socket) (resource := resource)

theorem p2_destination (cfg : Deployment) (socket seen : ProxyEndpoint)
    (path : String) :
    (resolveRoute cfg socket path).2 = some seen ↔
      socket = cfg.proxy ∧ path = cfg.resource ∧ seen = cfg.destination :=
  forwarding_uses_only_configured_destination (cfg := cfg) (socket := socket) (seen := seen) (path := path)


/-- P3: another path through the proxy is not delivered. -/
theorem p3_unlisted : outcome .otherProxyPath ≠ .delivered :=
  unlisted_resource_not_delivered 


end Unit50.Spec
