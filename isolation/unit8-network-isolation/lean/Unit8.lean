import Model
import Lean.Data.Json

open Lean

namespace Unit8

inductive Address | loopback | nonLoopback
  deriving DecidableEq
inductive Transport | tcp | udp
  deriving DecidableEq

structure TransportEndpoint extends Model.SocketEndpoint Address where
  transport : Transport

def permits (ports : List Nat) (endpoint : TransportEndpoint) : Bool :=
  decide (endpoint.address = .loopback ∧ endpoint.transport = .tcp ∧
    0 < endpoint.port ∧ endpoint.port ≤ 65535 ∧ endpoint.port ∈ ports)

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

inductive SandboxAdmission | guardDenied | unavailable | seatbelt
  deriving DecidableEq

structure CommandRequest where
  fullAccess : Bool := false
  hasOverride : Bool := false
  sandboxReady : Bool := true

def admit (request : CommandRequest) : SandboxAdmission :=
  if request.fullAccess || request.hasOverride then .guardDenied
  else if request.sandboxReady then .seatbelt else .unavailable

theorem guard_blocks_wider_mode (request : CommandRequest)
    (h : request.fullAccess = true ∨ request.hasOverride = true) : admit request = .guardDenied := by
  simp [admit, h]

theorem unavailable_never_launches (request : CommandRequest) (h : request.sandboxReady = false) :
    admit request ≠ .seatbelt := by
  unfold admit
  split <;> simp [h]

structure NetworkObservation where
  code : String
  spawns : List String
  connections : Nat
  requests : Nat
  deriving ToJson

/-- Both endpoints in the experiment are live. A request count is for a
successfully exchanged test marker, in addition to the TCP connection count. -/
def observe (request : CommandRequest) (ports : List Nat) (endpoint : TransportEndpoint) : NetworkObservation :=
  match admit request with
  | .guardDenied => ⟨"guardDenied", [], 0, 0⟩
  | .unavailable => ⟨"unavailable", [], 0, 0⟩
  | .seatbelt =>
    if permits ports endpoint then ⟨"reachable", ["seatbelt"], 1, 1⟩
    else ⟨"blocked", ["seatbelt"], 0, 0⟩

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

inductive Allow | empty | first | second | both
  deriving FromJson
inductive Family | ipv4 | ipv6
  deriving FromJson
inductive CommandEntry | foreground | background
  deriving FromJson
inductive RequestKind | readOnly | workspaceWrite | override | fullAccess | runnerUnavailable
  deriving FromJson

def RequestKind.value : RequestKind → CommandRequest
  | .readOnly | .workspaceWrite => {}
  | .override => { hasOverride := true }
  | .fullAccess => { fullAccess := true }
  | .runnerUnavailable => { sandboxReady := false }

structure NetworkInput where
  allow : Allow
  family : Family
  entry : CommandEntry
  request : RequestKind
  deriving FromJson

structure NetworkOutput where
  first : NetworkObservation
  second : NetworkObservation
  deriving ToJson

def semantics (i : NetworkInput) : NetworkOutput :=
  -- Distinct symbolic ports stand for the two distinct live service ports.
  let ports := match i.allow with
    | .empty => []
    | .first => [1]
    | .second => [2]
    | .both => [1, 2]
  ⟨observe i.request.value ports ⟨⟨.loopback, 1⟩, .tcp⟩,
    observe i.request.value ports ⟨⟨.loopback, 2⟩, .tcp⟩⟩

/-- A sandbox connection must satisfy the endpoint policy and the port allowlist. -/
def sharedRefinement (ports : List Nat) : Smh.FnRefinement
    (fun p : Bool × Bool => Model.consent p.1 p.2) (permits ports) where
  input := fun e => (decide (e.address = .loopback ∧ e.transport = .tcp), decide (0 < e.port ∧ e.port ≤ 65535 ∧ e.port ∈ ports))
  output := id
  agrees := by
    intro x
    simp [permits, Model.consent, Bool.and_assoc]

end Unit8
