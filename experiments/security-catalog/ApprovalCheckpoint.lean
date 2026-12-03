import ApprovalLog
import Checkpoint

namespace HarnessSecurity.ApprovalCheckpoint
open Lean ApprovalLog AuditQueue Checkpoint

abbrev Script := List (DiskAction Json)
def published (ops : Script) := (ops.flatMap lowerDisk).flatMap emitted

/-- Events of the captured session reach its owned JSONL writer in commit order.
Other writer actions can separate the two commits or follow the decision.
The failure branches retain only the operations reached before the failure. -/
def script (log : List Json) (between after : Script) (id : String) (c : Invocation)
    (q : Approval.Question) (st : Approval.Stages) (ta td : Json) (turn askOK decisionOK : Bool) : Script :=
  if !(reachesService q st && turn && askOK) then [] else
    [.publish (askedRow (nativeAsk id c) log.length ta)] ++ between ++
      (if decisionOK then [.publish (decidedRow id (outcome q) (log.length+1+(published between).length) td)] ++ after else [])

def allowed (s : State Json) (ops : Script) (ls : List Listener) (live aborted nativeEntry : Bool) :=
  nativeEntry && toolNext true false aborted (flush live ((ops.flatMap lowerDisk).foldl AuditQueue.step s) ls)

theorem approvals_synced_before_entry (s : State Json) (log : List Json) (between after : Script) (id : String)
    (c : Invocation) (q : Approval.Question) (st : Approval.Stages) (ta td : Json) (turn askOK decisionOK : Bool)
    (ls : List Listener) (d h : Status) (route : Listener.jsonl true d h ∈ ls) (live aborted : Bool)
    (entered : allowed s (script log between after id c q st ta td turn askOK decisionOK) ls live aborted
      (native log (published between) id c q st ta td turn askOK decisionOK).2 = true) :
    let rs := receipts s (script log between after id c q st ta td turn askOK decisionOK)
    rs.flatMap Receipt.rows = AuditQueue.pending s ++ [askedRow (nativeAsk id c) log.length ta] ++ published between ++
        [decidedRow id "allowed-once" (log.length+1+(published between).length) td] ++ published after ∧
      ∀ receipt ∈ rs, receipt.syscall "write" = .ok ∧ receipt.syscall "file-sync" = .ok ∧
        (receipt.materialized = false → receipt.syscall "link" = .ok ∧ receipt.syscall "session-dir-sync" = .ok) := by
  obtain ⟨body,gate⟩ := Bool.and_eq_true_iff.mp entered
  have ordered := top_level_receipt_contents _ _ _ _ _ route _ _ gate
  obtain ⟨t,a,b,_⟩ := native_body_evidence _ _ _ _ _ _ _ _ _ _ _ body
  subst turn; subst askOK; subst decisionOK
  cases reached : reachesService q st <;> simp [native,reached,run] at body
  obtain ⟨answer,_⟩ := body
  constructor
  · simpa [script,reached,lowerDisk,emitted,published,List.flatMap_append,List.append_assoc,answer] using ordered
  · intro r _
    exact syncs_before_batch_ack _ _ r.success

end HarnessSecurity.ApprovalCheckpoint
