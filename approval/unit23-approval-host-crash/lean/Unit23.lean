import Model
import Lean.Data.Json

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

def mayDispatch (activeHost : Nat) (approval : HostApproval) : Prop :=
  approval.host = activeHost ∧ approval.status = some (.decided .allowed)

theorem interrupted_pending_is_cancelled (approval : HostApproval) (pending : approval.status = none) :
    (close approval).status = some (.decided .cancelled) := by simp [close, pending]

theorem existing_decision_is_preserved (approval : HostApproval) (closed : approval.status ≠ none) :
    close approval = approval := by simp [close, closed]

theorem recovery_is_idempotent (approval : HostApproval) : close (close approval) = close approval := by
  by_cases h : approval.status = none <;> simp [close, h]

theorem delivery_cannot_reopen_a_cancelled_approval
    (approval : HostApproval) (answer : Answer) (cancelled : approval.status = some (.decided .cancelled)) :
    deliver approval answer = approval := by simp [deliver, cancelled]

theorem old_host_reply_does_not_settle_new_request
    (approval : HostApproval) (answer : Answer) (different : approval.host ≠ answer.host) :
    deliver approval answer = approval := by simp [deliver, different]

theorem old_stream_reply_does_not_settle_new_request
    (approval : HostApproval) (answer : Answer) (different : approval.stream ≠ answer.stream) :
    deliver approval answer = approval := by simp [deliver, different]

theorem reply_does_not_settle_another_request
    (approval : HostApproval) (answer : Answer) (different : approval.id ≠ answer.id) :
    deliver approval answer = approval := by simp [deliver, different]

theorem cancelled_approval_never_authorizes_dispatch (activeHost : Nat) (approval : HostApproval)
    (cancelled : approval.status = some (.decided .cancelled)) : ¬ mayDispatch activeHost approval := by
  simp [mayDispatch, cancelled]

theorem retired_host_grant_never_authorizes_dispatch (activeHost : Nat) (approval : HostApproval)
    (different : approval.host ≠ activeHost) : ¬ mayDispatch activeHost approval := by
  simp [mayDispatch, different]

theorem new_matching_allow_authorizes_dispatch (approval : HostApproval) (pending : approval.status = none) :
    mayDispatch approval.host (deliver approval ⟨approval.host, approval.stream, approval.id, true⟩) := by
  simp [deliver, mayDispatch, pending]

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

theorem missing_audit_decision_is_appended_once_with_the_original_id
    (id : Model.ApprovalId) (log : List AuditEvent) (hasAsk : asked id log = true)
    (missing : decisionFor id log = []) :
    closeAudit id log = log ++ [.decided id (.decided .cancelled)] ∧
    decisionFor id (closeAudit id log) = [.decided .cancelled] := by
  have repair : closeAudit id log = log ++ [.decided id (.decided .cancelled)] := by
    simp [closeAudit, hasAsk, missing]
  have appended : decisionFor id (log ++ [.decided id (.decided .cancelled)]) = decisionFor id log ++ [.decided .cancelled] := by
    simp [decisionFor, List.filterMap_append]
  exact ⟨repair, by rw [repair, appended, missing]; rfl⟩

theorem durable_audit_decision_is_left_intact
    (id : Model.ApprovalId) (log : List AuditEvent) (decided : decisionFor id log ≠ []) :
    closeAudit id log = log := by
  cases hasDecision : decisionFor id log with
  | nil => exact (decided hasDecision).elim
  | cons status rest => simp [closeAudit, hasDecision]

theorem closing_one_approval_preserves_every_other_ids_decisions
    (id other : Model.ApprovalId) (log : List AuditEvent) (different : id ≠ other) :
    decisionFor other (closeAudit id log) = decisionFor other log := by
  unfold closeAudit
  split <;> simp [decisionFor, List.filterMap_append, different]

theorem repeated_restart_does_not_append_another_audit_decision (id : Model.ApprovalId) (log : List AuditEvent) :
    closeAudit id (closeAudit id log) = closeAudit id log := by
  by_cases missing : decisionFor id log = []
  · cases hasAsk : asked id log with
    | false =>
      have same : closeAudit id log = log := by simp [closeAudit, hasAsk]
      exact congrArg (closeAudit id) same
    | true =>
      apply durable_audit_decision_is_left_intact
      rw [(missing_audit_decision_is_appended_once_with_the_original_id id log hasAsk missing).2]
      simp
  · exact congrArg (closeAudit id) (durable_audit_decision_is_left_intact id log missing)

/-- A restart scans the durable asks in journal order. On the old Host the
    audit projection receives no recovery events. Each repaired append is
    visible when processing later asks, including repeated IDs. -/
def settleAsks (ids : List Model.ApprovalId) (log : List AuditEvent) : List AuditEvent :=
  ids.foldl (fun journal id => closeAudit id journal) log

def restartAudit (repair : Bool) (log : List AuditEvent) : List AuditEvent :=
  if repair then settleAsks (log.filterMap fun | .asked id => some id | _ => none) log else log

private theorem asked_after_close (target id : Model.ApprovalId) (log : List AuditEvent) :
    asked target (closeAudit id log) = asked target log := by
  unfold closeAudit
  split <;> simp [asked, List.any_append]

theorem settleAsks_decisions (ids : List Model.ApprovalId) (log : List AuditEvent) (id : Model.ApprovalId) :
    decisionFor id (settleAsks ids log) =
      if id ∈ ids ∧ asked id log ∧ decisionFor id log = [] then [.decided .cancelled] else decisionFor id log := by
  induction ids generalizing log with
  | nil => simp [settleAsks]
  | cons x xs ih =>
    change decisionFor id (settleAsks xs (closeAudit x log)) = _
    rw [ih, asked_after_close]
    by_cases eq : x = id
    · subst x
      by_cases missing : decisionFor id log = []
      · cases h : asked id log with
        | false => simp [closeAudit, h, missing]
        | true =>
          rw [(missing_audit_decision_is_appended_once_with_the_original_id id log h missing).2]
          simp [missing]
      · simp [durable_audit_decision_is_left_intact id log missing, missing]
    · rw [closing_one_approval_preserves_every_other_ids_decisions x id log eq]
      simp [Ne.symm eq]

theorem restart_resolves_each_pending_ask (log : List AuditEvent) (id : Model.ApprovalId)
    (present : AuditEvent.asked id ∈ log) (pending : decisionFor id log = []) :
    decisionFor id (restartAudit false log) = [] ∧
    decisionFor id (restartAudit true log) = [.decided .cancelled] := by
  have seen : asked id log = true := List.any_eq_true.mpr ⟨_, present, by simp⟩
  exact ⟨pending, by simp [restartAudit, settleAsks_decisions, List.mem_filterMap, seen, pending];
                     exact ⟨_, present, rfl⟩⟩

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

def recoveredDecisions (ops : List AuditOp) : List (Model.ApprovalId × String) :=
  let log := ops.map fun op => match op.answer with
    | none => AuditEvent.asked op.id
    | some allow => .decided op.id (.decided (if allow then .allowed else .rejected))
  (restartAudit true log).drop log.length |>.filterMap fun
    | .decided id (.decided .cancelled) => some (id, "cancelled")
    | _ => none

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

/-- Closing a host cancels pending approvals and preserves existing decisions. -/
def sharedRefinement : Smh.FnRefinement
    (fun p => Model.terminalChoice (decide (p = none)) p (some (.decided .cancelled) : JournalDecision)) (fun a => (close a).status) where
  input := HostApproval.status
  output := id
  agrees := by
    intro x
    by_cases h : x.status = none <;> simp [close, Model.terminalChoice, h]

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

def coldDeliveryRefinement (s : Model.SessionState) (id : Model.ApprovalId) (host : Nat) (stream : String) :
    Smh.Refinement (Model.sessionProtocol s (auditInput id))
      (deliveryMachine (auditWindow s id host stream) id host stream) where
  state x := auditWindow x id host stream
  event := some
  init := rfl
  step x e := by
    cases h : x.asks id with
    | none => cases e <;> simp [Model.sessionProtocol, auditInput, Model.sessionStep, auditWindow,
                                deliveryMachine, Model.putAt, h]
    | some a =>
      cases a with | mk owner decision =>
        cases decision <;> cases e <;>
          simp [Model.sessionProtocol, auditInput, Model.sessionStep, auditWindow, deliveryMachine,
                Model.putAt, Model.closeApproval, close, deliver, h] <;> split <;> rfl

theorem coldDeliveryRefinementMixed (s : Model.SessionState) (id : Model.ApprovalId) (host : Nat) (stream : String) :
    Model.directorySlice.Tracks ((coldDeliveryRefinement s id host stream).state) :=
  Model.directorySlice.tracks _ (fun _ => rfl)

private def coldDeliveryRefinementDecoder (s : Model.SessionState) (id : Model.ApprovalId) (host : Nat) (stream : String) : Model.DecoderFor (coldDeliveryRefinement s id host stream) where
  read
    | .restart => some .restart
    | .answer asked .allowed => if asked = id then some (.reply true) else none
    | .answer asked .rejected => if asked = id then some (.reply false) else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all [auditInput] <;> grind
  covers := by intro x; cases x <;> simp [auditInput] <;> grind

def coldDeliveryRefinementExecution (s : Model.SessionState) (id : Model.ApprovalId) (host : Nat) (stream : String) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution Model.directorySlice (coldDeliveryRefinement s id host stream) (coldDeliveryRefinementDecoder s id host stream)) :=
  Model.protocolExecutionProjection Model.directorySlice (coldDeliveryRefinement s id host stream) (coldDeliveryRefinementMixed s id host stream) (coldDeliveryRefinementDecoder s id host stream)

theorem coldDeliveryRefinementInHost (s : Model.SessionState) (id : Model.ApprovalId) (host : Nat) (stream : String) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (coldDeliveryRefinementExecution s id host stream)) :=
  Model.replayInHost _

end Unit23
