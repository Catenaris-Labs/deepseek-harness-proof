import Unit32.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean Unit31

open Model (LoggedCall LoggedResult)

namespace Unit32

attribute [local simp] Model.replayClosed

theorem rejection_leaves_next_turn_available (v : View) (ids : List String) (h : ¬ids.Nodup) :
    applyTurn v ⟨v.nextTurn, "INVALID_RESPONSE", [ids], [], []⟩ =
      some ⟨v.nextTurn + 1, v.cards⟩ := by simp [applyTurn, h]

theorem cold_resume_then_append (ts : List RestartedTurn) (v : View) (t : RestartedTurn)
    (h : recover ts = some v) : recover (ts ++ [t]) = applyTurn v t := by
  simp [recover] at h ⊢
  simp [h]

theorem rejected_history_accepts_valid_followup (ts : List RestartedTurn) (v : View) (ids : List String)
    (bad : ¬ids.Nodup) (previous : recover ts = some v) (fresh : RestartedTurn) (after : View)
    (accepted : applyTurn ⟨v.nextTurn + 1,v.cards⟩ fresh = some after) :
    recover ((ts ++ [⟨v.nextTurn,"INVALID_RESPONSE",[ids],[],[]⟩]) ++ [fresh]) = some after := by
  have rejected := (cold_resume_then_append ts v ⟨v.nextTurn,"INVALID_RESPONSE",[ids],[],[]⟩ previous).trans
    (rejection_leaves_next_turn_available v ids bad)
  exact (cold_resume_then_append _ _ fresh rejected).trans accepted

/-- The following turn may use the exact ID that was duplicated in a rejected batch. -/
theorem completed_followup_reuses_rejected_id (ts : List RestartedTurn) (v : View) (previous : recover ts = some v)
    (id name arg value : String) (seq step : Nat) :
    let n := v.nextTurn + 1
    let c : LoggedCall := ⟨seq,n,step,⟨id⟩,name,arg⟩
    let r : LoggedResult := ⟨seq + 1,n,step,[seq],⟨⟨id⟩,false,[value]⟩⟩
    recover ((ts ++ [⟨v.nextTurn,"INVALID_RESPONSE",[[id,id]],[],[]⟩]) ++
      [⟨n,"completed",[],[c],[r]⟩]) = some ⟨n + 1,v.cards ++ [card c r.payload]⟩ := by
  dsimp only
  apply rejected_history_accepts_valid_followup _ _ _ (by simp) previous
  simp [applyTurn, owner, chatCards, cardsFor, writeResult, stepKey]

theorem recovered_steps_keep_two_cards (v : View) (a b : LoggedCall) (r s : LoggedResult)
    (n : Nat) (attempts : List (List String)) (w : View)
    (steps : a.step ≠ b.step)
    (hr : (r.turn,r.step,r.payload.id) = (a.turn,a.step,a.id))
    (hs : (s.turn,s.step,s.payload.id) = (b.turn,b.step,b.id))
    (ok : applyTurn v ⟨n,"completed",attempts,[a,b],[r,s]⟩ = some w) :
    w.cards = v.cards ++ [card a r.payload, card b s.payload] := by
  have pair := step_reuse_renders_own_results a b r s steps hr hs
  unfold applyTurn at ok
  split at ok <;> try contradiction
  simp at ok
  obtain ⟨_, rfl⟩ := ok
  simp [pair]

/-- The complete journal reader and incremental checker agree even when the
    first invalid record occurred in an earlier turn. -/
def readbackRefinement : Smh.Refinement (Model.historyFeed (α := RestartedTurn) [])
    (Model.checkedJournal (⟨1,[]⟩ : View) applyTurn) where
  state := recover
  event := some
  init := rfl
  step history t := by
    simp [Model.historyFeed,Model.checkedJournal,recover,List.foldlM_append]

theorem rejected_session_batch_can_resume (s : Model.SessionState) (t n : Nat)
    (calls : List (Model.ToolCallId × Model.CallHead)) (bad : ¬(calls.map Prod.fst).Nodup)
    (v : View) :
    Model.sessionStep s (.batch t n calls) = s ∧
    applyTurn v ⟨v.nextTurn,"INVALID_RESPONSE",[(calls.map Prod.fst).map Model.Identifier.raw],[],[]⟩ =
      some ⟨v.nextTurn + 1,v.cards⟩ := by
  refine ⟨Model.reject_entire_duplicate_batch (freeze := false) s t n calls bad, rejection_leaves_next_turn_available _ _ ?_⟩
  intro h
  exact bad (h.of_map _ (fun _ _ different eq => different (congrArg _ eq)))

def sessionClosedLog (initial : Model.SessionState)  : Smh.Refinement
    (Model.sessionProtocol initial (fun _ : Unit => .restart))
    (⟨(initial.history,initial.outstanding),fun (st : List Model.CallLogAction × List Model.CardOccurrence) (_ : Unit) =>
      (st.1 ++ st.2.map (fun c => ⟨false,c.callId⟩),[])⟩ : Smh.Machine _ Unit) where
  state s := (s.history,s.outstanding)
  event := some
  init := rfl
  step s e := by
    rfl

theorem sessionClosedLogMixed (initial : Model.SessionState) :
    Model.logSlice.Tracks ((sessionClosedLog initial).state) :=
  Model.logSlice.tracks _ (fun _ => rfl)

private def sessionClosedLogDecoder (initial : Model.SessionState) : Model.DecoderFor (sessionClosedLog initial) where
  read
    | .restart => some ()
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; simp

def sessionClosedLogExecution (initial : Model.SessionState) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution Model.logSlice (sessionClosedLog initial) (sessionClosedLogDecoder initial)) :=
  Model.protocolExecutionProjection Model.logSlice (sessionClosedLog initial) (sessionClosedLogMixed initial) (sessionClosedLogDecoder initial)

theorem readbackRefinementInHost :
    Model.HostSubstitution (readbackRefinement) :=
  Model.substituteInHost _

theorem sessionClosedLogInHost (initial : Model.SessionState) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionClosedLogExecution initial)) :=
  Model.replayInHost _

end Unit32
