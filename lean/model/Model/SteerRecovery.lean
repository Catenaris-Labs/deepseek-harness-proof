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

/-- Design alternative: one log record encodes the entire move. A torn record has
    no effect, a complete record changes both lanes in the same transition. -/
def applyMoveRecord (p : PromptIdentity) (complete : Bool) (s : SessionState) :=
  if complete then
    let removed := steerRows p.messageId .removeCanceled s.prompts
    {s with prompts := steerRows p.messageId .insertNextStep removed}
  else s

structure Schedule where
  prompt : PromptIdentity
  cut : Cut
  deriving Lean.FromJson

private def lead : PromptIdentity := ⟨⟨"lead"⟩,⟨"lead"⟩⟩

private def wake : PromptIdentity := ⟨⟨"wake"⟩,⟨"wake"⟩⟩

def recorded (s : SessionState) :=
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
  let queued := machine.run (history ++ [.submit p false])
  let boundary := match patched, input.cut with
    | true, .before | true, .removed => applyMoveRecord p false queued
    | true, .inserted => applyMoveRecord p true queued
    | _, cut => machine.runFrom queued (prefixFor p cut)
  let recovered := machine.step boundary .restart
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
