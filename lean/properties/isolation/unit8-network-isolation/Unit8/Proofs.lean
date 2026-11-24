import Unit8.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit8

theorem exact_allowlist (ports : List Nat) (endpoint : TransportEndpoint) :
    permits ports endpoint = true ↔
      endpoint.address = .loopback ∧ endpoint.transport = .tcp ∧
        0 < endpoint.port ∧ endpoint.port ≤ 65535 ∧ endpoint.port ∈ ports := by
  simp [permits]

theorem empty_refuses (endpoint : TransportEndpoint) : permits [] endpoint = false := by
  simp [permits]

theorem unlisted_refused (ports : List Nat) (endpoint : TransportEndpoint) (h : endpoint.port ∉ ports) :
    permits ports endpoint = false := by
  simp [permits, h]

theorem removing_ports_never_widens (narrow wide : List Nat) (endpoint : TransportEndpoint)
    (subset : ∀ port ∈ narrow, port ∈ wide) (allowed : permits narrow endpoint = true) :
    permits wide endpoint = true := by
  obtain ⟨address, transport, positive, bounded, listed⟩ := (exact_allowlist narrow endpoint).mp allowed
  exact (exact_allowlist wide endpoint).mpr ⟨address, transport, positive, bounded, subset _ listed⟩

theorem guard_blocks_wider_mode (request : CommandRequest)
    (h : request.fullAccess = true ∨ request.hasOverride = true) : admit request = .guardDenied := by
  simp [admit, h]

theorem unavailable_never_launches (request : CommandRequest) (h : request.sandboxReady = false) :
    admit request ≠ .seatbelt := by
  unfold admit
  split <;> simp [h]

theorem rejected_admission_never_spawns (request : CommandRequest) (ports : List Nat) (endpoint : TransportEndpoint)
    (denied : admit request ≠ .seatbelt) :
    (observe request ports endpoint).spawns = [] := by
  cases admitted : admit request <;> simp_all [observe]

theorem connection_iff_authorized (request : CommandRequest) (ports : List Nat) (endpoint : TransportEndpoint) :
    (observe request ports endpoint).connections = 1 ↔
    admit request = .seatbelt ∧ permits ports endpoint = true := by
  cases admitted : admit request <;> cases allowed : permits ports endpoint <;>
    simp [observe, admitted, allowed]

theorem rejected_connection_leaves_no_request (request : CommandRequest) (ports : List Nat) (endpoint : TransportEndpoint)
    (denied : permits ports endpoint = false) :
    (observe request ports endpoint).connections = 0 ∧ (observe request ports endpoint).requests = 0 := by
  cases admitted : admit request <;> simp [observe, admitted, denied]

/-- A sandbox connection must satisfy the endpoint policy and the port allowlist. -/
def sharedRefinement (ports : List Nat) : Smh.FnRefinement
    (fun p : Bool × Bool => Model.consent p.1 p.2) (permits ports) where
  input := fun e => (decide (e.address = .loopback ∧ e.transport = .tcp), decide (0 < e.port ∧ e.port ≤ 65535 ∧ e.port ∈ ports))
  output := id
  agrees := by
    intro x
    simp [permits, Model.consent, Bool.and_assoc]

theorem session_socket_policy (s : Model.SessionState) (e : TransportEndpoint) :
    Model.permitsEndpoint s.services.ports (sharedAddress e.address) (decide (e.transport = .tcp)) e.port =
      permits s.services.ports e := by
  obtain ⟨⟨address,port⟩,transport⟩ := e
  cases address <;> cases transport <;> simp [Model.permitsEndpoint,sharedAddress,permits]

def sessionAllowlist (endpoint : TransportEndpoint) :
    Smh.Refinement Model.sessionMachine (Model.currentValue false) where
  state s := Model.permitsEndpoint s.services.ports (sharedAddress endpoint.address)
    (decide (endpoint.transport = .tcp)) endpoint.port
  event e := (Model.portsEvent e).map (fun ports => permits ports endpoint)
  init := by simp [Model.sessionMachine,Model.permitsEndpoint,Model.currentValue]
  step s e := by
    change Model.permitsEndpoint (Model.sessionStep s e).services.ports _ _ _ = _
    have agrees := session_socket_policy (Model.sessionStep s e) endpoint
    rw [Model.ports_after_event] at *
    cases h : Model.portsEvent e <;> simp [h,Model.currentValue] at * <;> assumption

theorem networkRunner_matches_session (k : Model.CardOccurrence) (s : Model.SessionState)
    (events : List Model.SessionOp) :
    networkRunner k s events = (Model.sessionMachine.runFrom s events).services.launch k :=
  (Model.runner_after_trace s k events).symm

theorem allowlistMixed (endpoint : TransportEndpoint) :
    Model.servicesSlice.Tracks (sessionAllowlist endpoint).state :=
  Model.servicesSlice.tracks _ (fun _ => rfl)

end Unit8
