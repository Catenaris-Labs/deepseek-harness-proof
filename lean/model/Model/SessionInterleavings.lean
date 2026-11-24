import Model.ServiceLaws


namespace Model

def portsEvent : SessionOp → Option (List Nat)
  | .service (.policy ports _) => some ports
  | _ => none

inductive RunnerChange | launch (op : LaunchOp) | restart

/-- Decode with the pre-event call slot. The runner has its own lifetime:
    a cold restart resets its stage even for a retired occurrence. -/
def runnerChange (k : CardOccurrence) (s : SessionState) : SessionOp → Option RunnerChange
  | .service (.launch j op) => if j = k && liveOccurrence s k then some (.launch op) else none
  | .stop j => if j = k then some (.launch .cancel) else none
  | .restart => some .restart
  | _ => none

def runnerStep (stage : LaunchStage) : Option RunnerChange → LaunchStage
  | some (.launch op) => (launchStages false).step stage op
  | some .restart => .idle
  | none => stage

/-- Token history is scoped to a live occurrence. Cleanup removes the live
    chain, while inputs from other occurrences leave it untouched. -/
inductive TokenChange | enter (token : Nat) | clear

def tokenChange (k : CardOccurrence) (s : SessionState) : SessionOp → Option TokenChange
  | .signal j (.ptcEnter _ _ t) => if k = j && liveOccurrence s k then some (.enter t) else none
  | .stop j => if k = j then some .clear else none
  | .restart => some .clear
  | _ => none

def applyToken (tokens : List Nat) : Option TokenChange → List Nat
  | some (.enter t) => t :: tokens
  | some .clear => []
  | none => tokens

/-- Deploy an arbitrary consent path, capacity and aggregate byte limit for each occurrence.
    Declaration, stop, restart and the gateway all use the ordinary Host transition. -/
def configuredHost (policy : SessionId → CardOccurrence → CallPolicy) : Smh.Machine (SessionId → SessionState) RoutedOp :=
  ⟨fun sid => {surfaces := fun k => {policy := policy sid k}},hostJournal.step⟩

end Model
