import Model
import Lean.Data.Json


/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Unit8

inductive Address | loopback | nonLoopback
  deriving DecidableEq

inductive Transport | tcp | udp
  deriving DecidableEq

structure TransportEndpoint extends Model.SocketEndpoint Address where
  transport : Transport

def permits (ports : List Nat) (endpoint : TransportEndpoint) : Bool :=  -- N1
  decide (endpoint.address = .loopback ∧ endpoint.transport = .tcp ∧
    0 < endpoint.port ∧ endpoint.port ≤ 65535 ∧ endpoint.port ∈ ports)

inductive SandboxAdmission | guardDenied | unavailable | seatbelt
  deriving DecidableEq

structure CommandRequest where
  fullAccess : Bool := false
  hasOverride : Bool := false
  sandboxReady : Bool := true

def admit (request : CommandRequest) : SandboxAdmission :=  -- N2 N3
  if request.fullAccess || request.hasOverride then .guardDenied
  else if request.sandboxReady then .seatbelt else .unavailable

structure NetworkObservation where
  code : String
  spawns : List String
  connections : Nat
  requests : Nat
  deriving ToJson

/-- Both endpoints in the experiment are live. A request count is for a
successfully exchanged test marker, in addition to the TCP connection count. -/
def observe (request : CommandRequest) (ports : List Nat) (endpoint : TransportEndpoint) : NetworkObservation :=  -- N4
  match admit request with
  | .guardDenied => ⟨"guardDenied", [], 0, 0⟩
  | .unavailable => ⟨"unavailable", [], 0, 0⟩
  | .seatbelt =>
    if permits ports endpoint then ⟨"reachable", ["seatbelt"], 1, 1⟩
    else ⟨"blocked", ["seatbelt"], 0, 0⟩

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

def sharedAddress : Address → String | .loopback => "loopback" | .nonLoopback => "external"

/-- Fold accepted transitions using the call's liveness before each input. -/
def networkRunner (k : Model.CardOccurrence) (s : Model.SessionState) (events : List Model.SessionOp) :=
  (Model.sessionMachine.replayFrom (Model.runnerChange k) s events).foldl Model.runnerStep (s.services.launch k)

end Unit8
