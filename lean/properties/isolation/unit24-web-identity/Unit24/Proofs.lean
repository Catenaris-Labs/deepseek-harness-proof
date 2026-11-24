import Unit24.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit24

theorem viewer_reply_leaves_approval_and_executions_unchanged
    (pending : PeerApproval) (subject peer event : String) (mayAnswer : Bool) :
    allowOnce pending ⟨.viewer subject, mayAnswer, peer, event⟩ = pending := by
  simp [allowOnce]

theorem approval_reply_needs_interaction_authority (pending : PeerApproval) (peer event : String) :
    allowOnce pending ⟨.owner, false, peer, event⟩ = pending := by
  simp [allowOnce]

theorem owner_reply_is_bound_to_the_issuing_peer
    (pending : PeerApproval) (peer event : String) (other : pending.peer ≠ peer) :
    allowOnce pending ⟨.owner, true, peer, event⟩ = pending := by
  simp [allowOnce, other]

theorem owner_reply_is_bound_to_the_issuing_event
    (pending : PeerApproval) (peer event : String) (other : pending.event ≠ event) :
    allowOnce pending ⟨.owner, true, peer, event⟩ = pending := by
  simp [allowOnce, other]

theorem bound_owner_reply_runs_once (pending : PeerApproval) (waiting : pending.allowed = false) :
    let settled := allowOnce pending (ownerReply pending)
    settled.allowed = true ∧ settled.executions = pending.executions + 1 ∧
      allowOnce settled (ownerReply pending) = settled := by
  simp [allowOnce, ownerReply, waiting]

theorem viewer_cannot_use_owner_file_routes (file : FileDelivery) (subject : String) (route : FileRoute) :
    fileResponse route (.viewer subject) file = .denied := by
  rfl

theorem viewer_file_response_is_independent_of_file_content
    (a b : FileDelivery) (subject : String) (route : FileRoute) :
    fileResponse route (.viewer subject) a = fileResponse route (.viewer subject) b := by
  rfl

theorem sharing_the_transcript_does_not_grant_a_download (subject bytes : String) :
    mayReadTimeline (.viewer subject) ⟨bytes, true⟩ = true ∧
      fileResponse .readBytes (.viewer subject) ⟨bytes, true⟩ = .denied := by
  exact ⟨rfl, rfl⟩

theorem owner_download_returns_the_original_bytes (file : FileDelivery) :
    fileResponse .readBytes .owner file = .contents file.bytes ∧
      fileResponse .media .owner file = .contents file.bytes := by
  exact ⟨rfl, rfl⟩

/-- An owner sees its timeline; viewer access follows the share. -/
def sharedRefinement (f : FileDelivery) : Smh.FnRefinement
    (fun owner => Model.readShared owner f.timelineShared) (fun p => mayReadTimeline p f) where
  input := fun p => match p with | .owner => true | .viewer _ => false
  output := id
  agrees := by
    intro x
    cases x <;> rfl

/-- The projection keeps the issuing peer and event so a new transport cannot
    reuse the owner's first answer. The guarded operation is the ordinary allow reply. -/
def replyKeyRefinement (initial : PeerApproval) : Smh.Refinement
    (⟨initial,allowOnce⟩ : Smh.Machine PeerApproval Reply)
    (addressedReceipt (initial.peer,initial.event,initial.allowed)) where
  state s := (s.peer,s.event,s.allowed)
  event r := if r.principal = .owner ∧ r.mayAnswer then some (r.peer,r.event) else none
  init := rfl
  step s r := by
    cases principal : r.principal <;> cases access : r.mayAnswer <;>
      by_cases peer : s.peer = r.peer <;> by_cases event : s.event = r.event <;> cases old : s.allowed <;>
      simp [addressedReceipt,allowOnce,principal,access,peer,event,old]

/-- Track replays of this peer's allow reply from an arbitrary gateway state.
    The first accepted reply closes the actual ask as well as saving the receipt. -/
def sessionPeerReceipt (initial : Model.SessionState) (k : Model.CardOccurrence) (peer : String)
    (id : Model.ApprovalId) : Smh.Refinement
    (Model.sessionProtocol initial (fun capable => .signal k (.peerReply peer id true capable)))
    (⟨(Model.eligiblePeer initial k peer id, (initial.surfaces k).peerReceipts.contains (peer,id)),
      fun (st : Bool × Bool) (answer : Bool) => (st.1 && !answer, st.2 || (st.1 && answer))⟩ :
      Smh.Machine (Bool × Bool) Bool) where
  state s := (Model.eligiblePeer s k peer id,(s.surfaces k).peerReceipts.contains (peer,id))
  event := some
  init := rfl
  step s answer := by
    dsimp only [Model.sessionProtocol]
    cases answer with
    | false =>
      rw [Model.rejected_signal_stutters s k _ (by simp)]
      simp
    | true =>
      cases h : Model.eligiblePeer s k peer id with
      | false =>
        rw [Model.rejected_signal_stutters s k _ (by simp [h])]
        simp [h]
      | true =>
        simp only [Model.sessionStep,Model.applySignal,Model.decidePeer,Model.acceptsSignal,
          Bool.true_and,h,ite_true,Model.surfaceStep]
        simp [Model.eligiblePeer,Model.putAt,Model.liveOccurrence]

theorem sessionPeerReceiptMixed (initial : Model.SessionState) (k : Model.CardOccurrence) (peer : String)
    (id : Model.ApprovalId) :
    (Model.surfaceSlice k).Tracks ((sessionPeerReceipt initial k peer id).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

private def sessionPeerReceiptDecoder (initial : Model.SessionState) (k : Model.CardOccurrence) (peer : String)
    (id : Model.ApprovalId) : Model.DecoderFor (sessionPeerReceipt initial k peer id) where
  read
    | .signal j (.peerReply who asked true val) => if j = k ∧ who = peer ∧ asked = id then some val else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; simp

def sessionPeerReceiptExecution (initial : Model.SessionState) (k : Model.CardOccurrence) (peer : String)
    (id : Model.ApprovalId) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution (Model.surfaceSlice k) (sessionPeerReceipt initial k peer id) (sessionPeerReceiptDecoder initial k peer id)) :=
  Model.protocolExecutionProjection (Model.surfaceSlice k) (sessionPeerReceipt initial k peer id) (sessionPeerReceiptMixed initial k peer id) (sessionPeerReceiptDecoder initial k peer id)

theorem replyKeyRefinementInHost (initial : PeerApproval) :
    Model.HostSubstitution (replyKeyRefinement initial) :=
  Model.substituteInHost _

theorem sessionPeerReceiptInHost (initial : Model.SessionState) (k : Model.CardOccurrence) (peer : String)
    (id : Model.ApprovalId) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionPeerReceiptExecution initial k peer id)) :=
  Model.replayInHost _

end Unit24
