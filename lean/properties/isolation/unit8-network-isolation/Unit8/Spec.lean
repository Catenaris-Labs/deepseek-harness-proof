import Unit8.Proofs

/-! The rules of `spec/isolation/unit8-network-isolation.md` as theorems about the model.

`permits` is the port allowlist; `admit` is the guard and Seatbelt admission; `observe` is
the observed process and server effects of one connection request. The original
`2e39e70` and the fork `254a15c` agree on this unit: its comparison shows no difference and
no judge rejection on either. -/

open Lean

namespace Unit8.Spec

/-- N1: a connection is permitted exactly to a listed loopback TCP port; an empty list
refuses everything, and fewer ports never widen. -/
theorem n1_allowlist (ports : List Nat) (endpoint : TransportEndpoint) :
    (permits ports endpoint = true ↔ endpoint.address = .loopback ∧ endpoint.transport = .tcp ∧ 0 < endpoint.port ∧
      endpoint.port ≤ 65535 ∧ endpoint.port ∈ ports) ∧ permits [] endpoint = false :=
  ⟨exact_allowlist ports endpoint, empty_refuses endpoint⟩

theorem n1_narrow (narrow wide : List Nat) (endpoint : TransportEndpoint) (subset : ∀ port ∈ narrow, port ∈ wide)
    (allowed : permits narrow endpoint = true) : permits wide endpoint = true :=
  removing_ports_never_widens narrow wide endpoint subset allowed

/-- N2: without the Seatbelt sandbox nothing is spawned. -/
theorem n2_enforced (request : CommandRequest) (ports : List Nat) (endpoint : TransportEndpoint) (h : request.sandboxReady = false) :
    admit request ≠ .seatbelt ∧ (observe request ports endpoint).spawns = [] :=
  ⟨unavailable_never_launches request h,
    rejected_admission_never_spawns request ports endpoint (unavailable_never_launches request h)⟩

/-- N3: the guard refuses a call that asks for its own sandbox permissions or runs with
`danger-full-access`. -/
theorem n3_guard (request : CommandRequest) (h : request.fullAccess = true ∨ request.hasOverride = true) :
    admit request = .guardDenied := guard_blocks_wider_mode request h

/-- N4: the server sees a connection exactly when the call was admitted and the port
permitted; a refused port leaves no connection and no request. -/
theorem n4_observed (request : CommandRequest) (ports : List Nat) (endpoint : TransportEndpoint) :
    ((observe request ports endpoint).connections = 1 ↔ admit request = .seatbelt ∧ permits ports endpoint = true) ∧
      (permits ports endpoint = false →
        (observe request ports endpoint).connections = 0 ∧ (observe request ports endpoint).requests = 0) :=
  ⟨connection_iff_authorized request ports endpoint, rejected_connection_leaves_no_request request ports endpoint⟩

end Unit8.Spec
