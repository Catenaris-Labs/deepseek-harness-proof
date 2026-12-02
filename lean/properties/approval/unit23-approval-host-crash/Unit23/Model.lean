import Model
import Lean.Data.Json


/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Unit23

abbrev JournalDecision := Option Model.ApprovalOutcome

structure HostApproval where
  host : Nat
  stream : String
  id : Model.ApprovalId
  status : JournalDecision
  deriving DecidableEq

structure Answer where
  host : Nat
  stream : String
  id : Model.ApprovalId
  allow : Bool

def deliver (approval : HostApproval) (answer : Answer) : HostApproval :=
  if approval.host = answer.host ∧ approval.stream = answer.stream ∧
     approval.id = answer.id ∧ approval.status = none then
    { approval with status := if answer.allow then some (.decided .allowed) else some (.decided .rejected) }
  else approval

def close (approval : HostApproval) : HostApproval :=
  if approval.status = none then { approval with status := some (.decided .cancelled) } else approval

inductive AuditEvent | asked (id : Model.ApprovalId) | decided (id : Model.ApprovalId) (status : Model.ApprovalOutcome)

def asked (id : Model.ApprovalId) (log : List AuditEvent) : Bool :=
  log.any fun event => match event with
    | .asked candidate => candidate == id
    | .decided _ _ => false

def decisionFor (id : Model.ApprovalId) (log : List AuditEvent) : List Model.ApprovalOutcome :=
  log.filterMap fun event => match event with
    | .asked _ => none
    | .decided candidate status => if candidate = id then some status else none

def closeAudit (id : Model.ApprovalId) (log : List AuditEvent) : List AuditEvent :=
  if asked id log && (decisionFor id log).isEmpty then log ++ [.decided id (.decided .cancelled)]
  else log

/-- A restart scans the durable asks in journal order. On the old Host the
    audit projection receives no recovery events. Each repaired append is
    visible when processing later asks, including repeated IDs. -/
def settleAsks (ids : List Model.ApprovalId) (log : List AuditEvent) : List AuditEvent :=
  ids.foldl (fun journal id => closeAudit id journal) log

def restartAudit (repair : Bool) (log : List AuditEvent) : List AuditEvent :=
  if repair then settleAsks (log.filterMap fun | .asked id => some id | _ => none) log else log

inductive ApprovalRecoveryScenario | noNewRequest | newRequestPending
  deriving FromJson, DecidableEq

structure ApprovalRecoveryObservation where
  originalAsked : Nat
  originalDecisions : List String
  recoveredViewDecisions : List String
  recoveredDiskDecisions : List String
  secondRestartDecisions : List String
  secondRestartAuditUnchanged : Bool
  priorDecisionPreserved : Bool
  priorEffects : Nat
  effectsAfterSecondRestart : Nat × Nat
  staleReceipt : String
  oldApprovalVisibleAfterReload : Bool
  interruptionShown : Bool
  oldTurnEnds : List String
  oldToolErrors : List String
  originalEffects : Nat
  recoveredEffects : Nat
  effectsAfterStale : Nat
  finalOldEffects : Nat
  coldModelRequestsBeforeWake : Nat
  freshAsked : Nat
  distinctFreshIdentity : Bool
  freshDecisionsAfterStale : List String
  freshCardPendingAfterStale : Bool
  freshEffectsAfterStale : Nat
  finalFreshDecisions : List String
  finalFreshEffects : Nat
  finalTurnEnds : List String
  deriving FromJson

def approvalPending (host : Nat) (stream : String) (id : Model.ApprovalId) : HostApproval := ⟨host, stream, id, none⟩

def verdictName : JournalDecision → String
  | none => "pending"
  | some (.decided .allowed) => "allowed-once"
  | some (.decided .rejected) => "rejected"
  | some (.decided .cancelled) => "cancelled"
  | some .unavailable => "unavailable"

def missingTerminalReason := "durable approval/asked has no terminal approval/decided after cold recovery"

def judge (scenario : ApprovalRecoveryScenario) (out : ApprovalRecoveryObservation) : Option String := do
  let old := approvalPending 1 "old-stream" ⟨"old-id"⟩
  let fresh := approvalPending 2 "new-stream" ⟨"new-id"⟩
  let late : Answer := ⟨old.host, old.stream, old.id, true⟩
  if out.originalAsked != 1 || out.originalDecisions != [] ||
      out.originalEffects != 0 || out.recoveredEffects != 0 || out.effectsAfterStale != 0 ||
      out.finalOldEffects != 0 || out.effectsAfterSecondRestart.1 != 0 || out.coldModelRequestsBeforeWake != 0 then
    return "the pending old call ran or was replayed"
  if !out.secondRestartAuditUnchanged || !out.priorDecisionPreserved ||
      out.effectsAfterSecondRestart.2 != out.finalFreshEffects then
    return "another restart changed an existing decision or repeated a tool effect"
  if out.staleReceipt != "retired-stream" || out.oldApprovalVisibleAfterReload || !out.interruptionShown ||
      out.oldTurnEnds != ["interrupted"] || out.oldToolErrors != ["TOOL_OUTCOME_UNKNOWN"] then
    return "a stale reply remained actionable or the old turn was not closed"
  if scenario = .newRequestPending then
    let afterLate := deliver fresh late
    let allowed := deliver afterLate ⟨fresh.host, fresh.stream, fresh.id, true⟩
    if out.priorEffects != 1 || out.freshAsked != 1 || !out.distinctFreshIdentity || !out.freshCardPendingAfterStale ||
        out.freshDecisionsAfterStale != [] || out.freshEffectsAfterStale != 0 ||
        out.finalFreshDecisions != [verdictName allowed.status] || out.finalFreshEffects != 1 ||
        out.finalTurnEnds != ["interrupted", "completed"] then
      return "the old answer affected the new approval or its independent allow-once did not work"
  else
    if out.priorEffects != 0 || out.freshAsked != 0 || out.finalFreshEffects != 0 || out.finalTurnEnds != ["interrupted"] then
      return "new work appeared without a new prompt"
  let repaired := restartAudit true [.asked old.id]
  let expected := (decisionFor old.id repaired).map (verdictName ∘ some)
  let restarted := (decisionFor old.id (restartAudit true repaired)).map (verdictName ∘ some)
  if out.recoveredViewDecisions != expected || out.recoveredDiskDecisions != expected ||
      out.secondRestartDecisions != restarted then
    return missingTerminalReason
  none

structure AuditOp where
  id : Model.ApprovalId
  answer : Option Bool
  deriving FromJson

/-- The decisions cold recovery appends, for the original `2e39e70` (`repair := false`: an
asked approval stays without a decision, issue 6) or the fork `254a15c`, which cancels it. -/
def recoveredDecisionsFor (repair : Bool) (ops : List AuditOp) : List (Model.ApprovalId × String) :=
  let log := ops.map fun op => match op.answer with
    | none => AuditEvent.asked op.id
    | some allow => .decided op.id (.decided (if allow then .allowed else .rejected))
  (restartAudit repair log).drop log.length |>.filterMap fun
    | .decided id (.decided .cancelled) => some (id, "cancelled")
    | _ => none

def recoveredDecisions := recoveredDecisionsFor false

inductive HostOp | cut | restart | adopt | newAsk | late | newAllow
  deriving FromJson

structure HostScript where
  fresh : Bool
  repair : Bool
  ops : List HostOp
  deriving FromJson

def hostFrames (i : HostScript) : List Json := Id.run do
  let old := approvalPending 1 "old" ⟨"old"⟩
  let mut fresh := approvalPending 2 "new" ⟨"fresh"⟩
  let mut hasFresh := false
  let mut log : List AuditEvent := (if i.fresh then [.asked ⟨"prior"⟩, .decided ⟨"prior"⟩ (.decided .allowed)] else []) ++ [.asked old.id]
  let mut frames := []
  for op in i.ops do
    match op with
    | .restart => log := restartAudit i.repair log
    | .newAsk => hasFresh := true; log := log ++ [.asked fresh.id]
    | .late => fresh := deliver fresh ⟨old.host,old.stream,old.id,true⟩
    | .newAllow =>
      fresh := deliver fresh ⟨fresh.host,fresh.stream,fresh.id,true⟩
      if let some decision := fresh.status then
        log := log ++ [.decided fresh.id decision]
    | _ => pure ()
    let row := fun id => (decide (asked id log), (decisionFor id log).map (verdictName ∘ some))
    frames := frames ++ [Json.mkObj [("prior",toJson (row ⟨"prior"⟩)), ("old",toJson (row ⟨"old"⟩)),
      ("fresh",toJson (row ⟨"fresh"⟩)), ("effects",toJson [if i.fresh then 1 else 0,0,
        if hasFresh && fresh.status == some (.decided .allowed) then 1 else 0])]]
  return frames

inductive WindowOp | renew | savedB | allowA | allowB
  deriving FromJson, DecidableEq

/-- Two requests on one Host. A replacement stream receives the pending
request again. A reply from the retired stream retains its original identity. -/
def windowDecisions (ops : List WindowOp) : List (Bool × Bool) := Id.run do
  let mut stream := "initial"
  let mut a := approvalPending 1 stream ⟨"a"⟩
  let mut b := approvalPending 1 stream ⟨"b"⟩
  let mut rows := #[]
  for op in ops do
    if op == .renew then
      stream := "current"
      a := {a with stream := stream}
      b := {b with stream := stream}
    else
      let reply := Answer.mk 1 (if op == .savedB then "initial" else stream)
        (if op == .allowA then ⟨"a"⟩ else ⟨"b"⟩) true
      a := deliver a reply
      b := deliver b reply
    rows := rows.push (a.status == some (.decided .allowed), b.status == some (.decided .allowed))
  return rows.toList

/-- Follow the original approval ID across answers and repeated cold opens. The
    unit observes the Host generation and stream in addition to the decision. -/
inductive AuditDelivery | restart | reply (allow : Bool)

def auditInput (id : Model.ApprovalId) : AuditDelivery → Model.SessionOp
  | .restart => .restart
  | .reply allow => .answer id (if allow then .allowed else .rejected)

def auditWindow (s : Model.SessionState) (id : Model.ApprovalId) (host : Nat) (stream : String) :=
  (s.asks id).map fun a => HostApproval.mk host stream id (a.decision.map .decided)

def deliveryMachine (initial : Option HostApproval) (id : Model.ApprovalId) (host : Nat)
    (stream : String) : Smh.Machine (Option HostApproval) AuditDelivery where
  init := initial
  step a e := a.map fun record => match e with
    | .restart => close record
    | .reply allow => deliver record ⟨host,stream,id,allow⟩

end Unit23
