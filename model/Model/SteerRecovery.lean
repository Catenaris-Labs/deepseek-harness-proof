import Model.Session

namespace Model.SteerRecovery

/-- Which durable part of moving an accepted prompt was present on cold open. -/
inductive Cut | before | removed | inserted | claim
  deriving Lean.FromJson

def prefixFor (p : PromptIdentity) : Cut → List SessionOp
  | .before => []
  | .removed => [.steer p.messageId .removeCanceled]
  | .inserted => [.steer p.messageId .removeCanceled, .steer p.messageId .insertNextStep]
  | .claim => [.claim true]

def cold (patched : Bool) (p : PromptIdentity) (cut : Cut) :=
  (recoveryMachine patched).run ([.submit p false] ++ prefixFor p cut ++ [.restart])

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

/-- Design alternative: one log record encodes the entire move. A torn record has
    no effect, a complete record changes both lanes in the same transition. -/
def applyMoveRecord (p : PromptIdentity) (complete : Bool) (s : SessionState) :=
  if complete then
    let removed := steerRows p.messageId .removeCanceled s.prompts
    {s with prompts := steerRows p.messageId .insertNextStep removed}
  else s

theorem atomic_move_survives_restart (p : PromptIdentity) (patched complete : Bool) :
    let initial := sessionStep {} (.submit p false)
    let after := (recoveryMachine patched).step (applyMoveRecord p complete initial) .restart
    after.prompts = [⟨p,complete,.queued⟩] := by
  cases patched <;> cases complete <;> simp [sessionStep,applyMoveRecord,steerRows,recoveryMachine,promptJournal]

structure Schedule where
  prompt : PromptIdentity
  cut : Cut
  deriving Lean.FromJson

private def lead : PromptIdentity := ⟨⟨"lead"⟩,⟨"lead"⟩⟩
private def wake : PromptIdentity := ⟨⟨"wake"⟩,⟨"wake"⟩⟩

private def recorded (s : SessionState) :=
  (s.prompts.filter (fun r => r.place == .recorded)).map PromptRow.identity

/-- A normal turn claims pending inputs and admits those messages to the model.
    The fixture has at most two queued turns after the explicit wake. -/
private def normalTurn (s : SessionState) : SessionState :=
  let claimed := sessionStep s (.claim true)
  (claimed.prompts.filter (fun r => r.place == .claimed)).foldl
    (fun next r => sessionStep next (.recordUser r.identity)) claimed

def replay (patched : Bool) (input : Schedule) : Lean.Json := Id.run do
  let p := input.prompt
  let isClaim := match input.cut with | .claim => true | _ => false
  let history := if isClaim then [] else [.submit lead false, .claim true, .recordUser lead]
  let machine := recoveryMachine patched
  let recovered := machine.run (history ++ [.submit p false] ++ prefixFor p input.cut ++ [.restart])
  let retried := machine.step recovered (.submit p false)
  let lane := fun s atStep => (queuedAt s atStep).map PromptIdentity.messageId
  let display := fun (q : PromptIdentity) =>
    if q = lead then "STEER_TEST_LEAD" else if q = wake then "STEER_TEST_WAKE"
    else if isClaim then "U21_CLAIMED" else "STEER_TEST_TARGET"
  let users := fun s => (recorded s).map display
  let first := normalTurn (machine.step retried (.submit wake false))
  let requests := if (queuedAt first.prompts false).isEmpty then [users first]
    else [users first,users (normalTurn first)]
  let accepted := retried.prompts.any (fun r => r.identity.requestId == p.requestId)
  return Lean.Json.mkObj [("nextTurn",Lean.toJson (lane recovered.prompts false)),
    ("nextStep",Lean.toJson (lane recovered.prompts true)),("users",Lean.toJson (users recovered)),
    ("retry",Lean.Json.mkObj [("accepted",Lean.toJson accepted)]),
    ("requeued",Lean.toJson (retried.prompts != recovered.prompts)),("modelRequests",Lean.toJson requests)]

end Model.SteerRecovery
