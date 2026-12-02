import Proofs
import PermissionProof

namespace HarnessSecurity.Approval
open Pure PermissionEntry

/-- Observable completion of one service request. abortFirst records which
resolver won, rather than treating a later abort as retroactive. -/
def answer (policy outcome : String) (abortedInitially abortFirst threw : Bool) :=
  if abortedInitially then "cancelled"
  else if policy = "never" then "rejected"
  else if abortFirst then "cancelled"
  else if threw then "unavailable"
  else dshNormalAnswer outcome

theorem service_grant_iff (policy raw : String) (early race threw : Bool) :
    dshAllowsReply (answer policy raw early race threw) = true ↔
    early = false ∧ policy ≠ "never" ∧ race = false ∧ threw = false ∧ raw = "allowed-once" := by
  have norm := dsh_approval_grants_iff "" raw
  simp [dshPolicyAnswer] at norm
  cases early <;> cases race <;> cases threw <;> by_cases h : policy = "never" <;>
    simp_all [answer,dshAllowsReply]

structure Question where
  service : Bool
  agent : Bool
  policy : String
  earlyAbort : Bool
  abortWon : Bool
  answerThrew : Bool
  raw : String

def accepted (q : Question) : Prop :=
  q.service = true ∧ q.agent = true ∧ q.earlyAbort = false ∧ q.policy ≠ "never" ∧
  q.abortWon = false ∧ q.answerThrew = false ∧ q.raw = "allowed-once"

def effective (gate : String) (q : Question) : String :=
  let allow := q.service && q.agent &&
    dshAllowsReply (answer q.policy q.raw q.earlyAbort q.abortWon q.answerThrew)
  dshEffective gate (if allow then "allow" else "deny")

theorem effective_iff (gate : String) (q : Question) :
    effective gate q = "allow" ↔ gate = "allow" ∨ (gate = "ask" ∧ accepted q) := by
  by_cases ask : gate = "ask"
  · simp [ask,effective,dshEffective,accepted,service_grant_iff,and_assoc]
  · simp [ask,effective,dshEffective]

/-- Each flag describes a specific source control point, including every
early return of prepare before dispatch. body is observed at the registered
execute call, regardless of what the tool subsequently returns. -/
structure Stages where
  ready : Bool
  cancelledOnEntry : Bool
  guardDenied : Bool
  cancelledAsk : Bool
  cancelledLate : Bool
  prepareThrew : Bool
  delegated : Bool
  abortedAtBody : Bool
  found : Bool

def admitsBody (gate : String) (q : Question) (s : Stages) :=
  s.ready && !s.cancelledOnEntry &&
  dshMayEnter (effective gate q) s.guardDenied s.cancelledAsk s.cancelledLate s.prepareThrew
    s.delegated s.abortedAtBody s.found

def runnable (s : Stages) : Prop :=
  s.ready = true ∧ s.cancelledOnEntry = false ∧ s.guardDenied = false ∧
  s.cancelledAsk = false ∧ s.cancelledLate = false ∧ s.prepareThrew = false ∧
  s.delegated = true ∧ s.abortedAtBody = false ∧ s.found = true

private theorem dispatch_iff (d : String) (g c l e : Bool) :
    dshMayDispatch d g c l e = true ↔ d = "allow" ∧ g = false ∧ c = false ∧ l = false ∧ e = false := by
  cases e <;> cases c <;> cases g <;> cases l <;>
    by_cases h : d = "allow" <;> by_cases k : d = "cancel" <;>
    simp_all [dshMayDispatch,dshDispatch,dshPrepare,dshFailure]

theorem tool_body_iff (gate : String) (q : Question) (s : Stages) :
    admitsBody gate q s = true ↔
      (gate = "allow" ∨ (gate = "ask" ∧ accepted q)) ∧ runnable s := by
  simp only [admitsBody,dshMayEnter,Bool.and_eq_true,Bool.not_eq_true',dispatch_iff,effective_iff,runnable]
  cases s.delegated <;> cases s.abortedAtBody <;> simp [dshNativeBody]
  all_goals tauto

end HarnessSecurity.Approval
