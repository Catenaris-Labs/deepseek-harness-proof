import Model.SteerRecovery
import Model.Session
import Model.Proofs.Session

namespace Model.SteerRecovery

theorem before_keeps_next_turn (patched : Bool) (p : PromptIdentity) :
    (cold patched p .before).prompts = [⟨p,false,.queued⟩] := by cases patched <;> rfl

theorem inserted_keeps_next_step (patched : Bool) (p : PromptIdentity) :
    (cold patched p .inserted).prompts = [⟨p,true,.queued⟩] := by
  cases patched <;> simp [cold,prefixFor,Smh.Machine.run,Smh.Machine.runFrom,recoveryMachine,
    sessionStep,steerRows,promptJournal]

/-- The receipt survives with no pending or recorded message, including after a retry
    which would allocate a fresh message ID if it were admitted. -/
theorem removed_loses_prompt_on_retry (patched : Bool) (p retry : PromptIdentity)
    (sameRequest : retry.requestId = p.requestId) :
    (cold patched p .removed).prompts = [⟨p,false,.lost⟩] ∧
    sessionStep (cold patched p .removed) (.submit retry false) = cold patched p .removed := by
  have h : (cold patched p .removed).prompts = [⟨p,false,.lost⟩] := by
    cases patched <;> simp [cold,prefixFor,Smh.Machine.run,Smh.Machine.runFrom,recoveryMachine,
      sessionStep,steerRows,promptJournal]
  exact ⟨h, by simp [sessionStep,h,sameRequest]⟩

theorem claim_restart_depends_on_baseline (patched : Bool) (p : PromptIdentity) :
    (cold patched p .claim).prompts = [⟨p,false,if patched then .queued else .lost⟩] := by
  cases patched <;> rfl

theorem atomic_move_survives_restart (p : PromptIdentity) (patched complete : Bool) :
    let initial := sessionStep {} (.submit p false)
    let after := (recoveryMachine patched).step (applyMoveRecord p complete initial) .restart
    after.prompts = [⟨p,complete,.queued⟩] := by
  cases patched <;> cases complete <;> simp [sessionStep,applyMoveRecord,steerRows,recoveryMachine,promptJournal]

end Model.SteerRecovery
