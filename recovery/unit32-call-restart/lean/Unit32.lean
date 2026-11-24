import Model
import Unit31

open Lean Unit31
open Model (LoggedCall LoggedResult)
namespace Unit32

attribute [local simp] Model.replayClosed

/-- Projection of a physically settled native-tool turn in one session. -/
structure RestartedTurn where
  number : Nat
  terminal : String
  attempts : List (List String)
  calls : List LoggedCall
  results : List LoggedResult
  deriving FromJson, DecidableEq

structure View where
  nextTurn : Nat
  cards : List Card
  deriving DecidableEq

def applyTurn (v : View) (t : RestartedTurn) : Option View :=
  if t.number ≠ v.nextTurn then none
  else if t.terminal = "INVALID_RESPONSE" then
    match t.attempts with
    | [ids] => if ¬ids.Nodup ∧ t.calls.isEmpty ∧ t.results.isEmpty then some ⟨v.nextTurn + 1, v.cards⟩ else none
    | _ => none
  else
    let linked := (t.calls.zip t.results).all fun (c,r) =>
      c.turn == t.number && r.turn == c.turn && r.step == c.step && r.payload.id == c.id &&
      r.seq > c.seq && owner t.calls r.sources == some c
    let cards := chatCards t.calls t.results
    if t.terminal = "completed" ∧ t.calls.length = t.results.length ∧ linked ∧
        cards = cardsFor t.calls t.results ∧ cards.length = t.calls.length then
      some ⟨v.nextTurn + 1, v.cards ++ cards⟩
    else none

def recover (ts : List RestartedTurn) : Option View :=
  Model.replayClosed applyTurn ⟨1, []⟩ ts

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

inductive CallRestartScenario | rejected | split deriving FromJson, DecidableEq
structure CallRestartTrace where
  before : List RestartedTurn
  cold : List RestartedTurn
  after : List RestartedTurn
  warmCards : List Card
  coldCards : List Card
  refreshed : List Card
  finalCards : List Card
  deriving FromJson

def judge (s : CallRestartScenario) (o : CallRestartTrace) : Option String := Id.run do
  if o.before != o.cold then return some "cold history changed"
  let [t] := o.cold | return some "expected one pre-crash turn"
  let some v := recover o.cold | return some "unrecoverable history"
  if o.warmCards != v.cards || o.coldCards != v.cards || o.refreshed != v.cards then
    return some "restored cards differ from audit"
  let id := "u32-reused"
  match s with
  | .rejected =>
    if t.terminal != "INVALID_RESPONSE" || t.attempts != [[id,id]] then return some "missing rejected batch"
    let [prior, fresh] := o.after | return some "followup did not complete"
    let [c] := fresh.calls | return some "expected one fresh call"
    if prior != t || fresh.terminal != "completed" || c.id != ⟨id⟩ || c.arg != "ARG_FRESH" then
      return some "wrong continuation"
  | .split =>
    let [a,b] := t.calls | return some "expected two calls"
    if t.terminal != "completed" || a.id != ⟨id⟩ || b.id != ⟨id⟩ || a.step >= b.step ||
        a.arg != "ARG_ALPHA" || b.arg != "ARG_BETA" || o.after != o.cold then return some "wrong split history"
  let some final := recover o.after | return some "unrecoverable final history"
  let expected : List Card := match s with
    | .rejected => [⟨⟨2, ⟨id⟩, "ok", ["RESULT_FRESH"]⟩, "unit32_probe"⟩]
    | .split => [⟨⟨1, ⟨id⟩, "ok", ["RESULT_ALPHA"]⟩, "unit32_probe"⟩,⟨⟨1, ⟨id⟩, "error", ["RESULT_BETA"]⟩, "unit32_probe"⟩]
  if final.cards != expected || o.finalCards != expected then return some "wrong final results"
  return none
/-- The fixture numbers calls by their positions in its own journal. The browser
    comparison uses turn and call ownership, independently of Host sequence allocation. -/
private def exampleJournals (scenario : CallRestartScenario) : List (List RestartedTurn) :=
  let id := "u32-reused"
  let call := fun n step seq arg => LoggedCall.mk seq n step ⟨id⟩ "unit32_probe" arg
  let result := fun (c : LoggedCall) failed value => LoggedResult.mk (c.seq+1) c.turn c.step [c.seq] ⟨⟨id⟩,failed,[value]⟩
  let single := fun n =>
    let c := call n 1 2 "ARG_FRESH"
    RestartedTurn.mk n "completed" [] [c] [result c false "RESULT_FRESH"]
  let a := call 1 1 2 "ARG_ALPHA"
  let b := call 1 2 6 "ARG_BETA"
  let first : RestartedTurn := match scenario with
    | .rejected => ⟨1,"INVALID_RESPONSE",[[id,id]],[],[]⟩
    | .split => ⟨1,"completed",[],[a,b],[result a false "RESULT_ALPHA",result b true "RESULT_BETA"]⟩
  let after := if scenario == .rejected then [first,single 2] else [first]
  [[first],after]

def predictedCards (scenario : CallRestartScenario) :=
  (exampleJournals scenario).map fun journal => (recover journal).map View.cards

def restartSteps (scenario : CallRestartScenario) : List Json := Id.run do
  let [before, after] := exampleJournals scenario | return []
  let frame := fun (ts : List RestartedTurn) => Json.mkObj [
    ("ends", toJson (ts.map RestartedTurn.terminal)), ("effects", toJson ((ts.flatMap RestartedTurn.calls).map LoggedCall.arg)),
    ("rounds", toJson (ts.map fun t => 1 + t.calls.length).sum)]
  return List.replicate 5 (frame before) ++ (if scenario == .rejected then [frame after] else [])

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

def sessionTrace  : Smh.Refinement Model.observedSession
    (Model.checkedJournal (⟨1,[]⟩ : View) applyTurn) :=
  Model.observeUnit (readbackRefinement) fun
    | .batch turn _ calls =>
      let ids := calls.map (fun c => c.1.raw)
      if ids.Nodup then none else some ⟨turn,"INVALID_RESPONSE",[ids],[],[]⟩
    | _ => none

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
