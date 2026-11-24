import Model
import Lean.Data.Json


/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Unit9

inductive WebCallPhase | idle | pending | allowed | rejected | executed
  deriving DecidableEq

structure ApprovalPanel where
  online : Bool := true
  status : Model.ApprovalSlot → WebCallPhase := fun _ => .idle

def ApprovalPanel.update (s : ApprovalPanel) (call : Model.ApprovalSlot) (next : WebCallPhase) : ApprovalPanel :=
  { s with status := fun current => if current = call then next else s.status current }

def ask (s : ApprovalPanel) (call : Model.ApprovalSlot) : ApprovalPanel :=
  if s.status call = .idle then s.update call .pending else s

def dispatch (s : ApprovalPanel) (call : Model.ApprovalSlot) : ApprovalPanel :=
  if s.status call = .allowed then s.update call .executed else s

def disconnect (s : ApprovalPanel) : ApprovalPanel := { s with online := false }

def reconnect (s : ApprovalPanel) : ApprovalPanel := { s with online := true }

structure CallObservation where
  asks : Nat
  decisions : List Model.ApprovalOutcomeText
  ran : Bool
  deriving DecidableEq, FromJson, ToJson

def observe : WebCallPhase → CallObservation
  | .idle => ⟨0, [], false⟩
  | .pending => ⟨1, [], false⟩
  | .allowed => ⟨1, ["allowed-once"], false⟩
  | .rejected => ⟨1, ["rejected"], false⟩
  | .executed => ⟨1, ["allowed-once"], true⟩

structure ApprovalPanelSnapshot extends Model.ApprovalPair CallObservation where
  visible : List Model.ApprovalSlot
  deriving FromJson

inductive ApprovalPanelEvent | request (c : Model.ApprovalSlot) | reply (c : Model.ApprovalSlot) (allow : Bool)
  | run (c : Model.ApprovalSlot) | offline | online

structure WebApprovalInput where
  parallel : Bool
  reconnects : Bool
  first : Model.ApprovalSlot
  secondAllowed : Bool
  deriving FromJson

structure WebApprovalOutput where
  first : ApprovalPanelSnapshot
  second : ApprovalPanelSnapshot
  final : ApprovalPanelSnapshot
  deriving FromJson

/-- A wire trace drives the Gateway through one owner connection at a time. -/
inductive ApprovalWireEvent | askA | askB | allowA | allowB | denyA | denyB | down | up
  deriving FromJson

def ApprovalWireEvent.event : ApprovalWireEvent → ApprovalPanelEvent
  | .askA => .request .a | .askB => .request .b
  | .allowA => .reply .a true | .allowB => .reply .b true
  | .denyA => .reply .a false | .denyB => .reply .b false
  | .down => .offline | .up => .online

structure ComposerInput where
  delivered : List Model.ApprovalSlot
  parallel : Bool
  secondAllowed : Bool
  deriving FromJson

def gatePhase : WebCallPhase → Model.GatePhase
  | .idle => .idle | .pending => .pending | .allowed => .allowed
  | .rejected => .rejected | .executed => .executed

def selectedEvent (k : Model.ApprovalSlot) : ApprovalPanelEvent → Option Model.PanelOp
  | .offline => some (.connection false)
  | .online => some (.connection true)
  | .request id => if id = k then some .ask else none
  | .reply id v => if id = k then some (.reply v) else none
  | .run id => if id = k then some .dispatch else none

def panelInput (slot : Model.ApprovalSlot) : Model.PanelOp → ApprovalPanelEvent
  | .connection true => .online
  | .connection false => .offline
  | .ask => .request slot
  | .reply allow => .reply slot allow
  | .dispatch => .run slot

end Unit9
