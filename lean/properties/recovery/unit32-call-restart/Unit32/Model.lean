import Model
import Unit31


/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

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

/-- The original `2e39e70`'s first turn. It dispatches both calls of the repeated batch
(`Unit31.admitOriginal`) and runs them one after the other; serializing the next model
request then fails on the repeated ID (`llm-deepseek` `serialize.ts`, `INVALID_REQUEST`),
after one model round. The split scenario's turn is the same as the fork's. -/
def originalTurn (scenario : CallRestartScenario) : RestartedTurn :=
  let id := "u32-reused"
  let call := fun step seq arg => LoggedCall.mk seq 1 step ⟨id⟩ "unit32_probe" arg
  let result := fun (c : LoggedCall) failed value => LoggedResult.mk (c.seq+1) c.turn c.step [c.seq] ⟨⟨id⟩,failed,[value]⟩
  let (a, b) := match scenario with
    | .rejected => (call 1 2 "ARG_ALPHA", call 1 4 "ARG_BETA")
    | .split => (call 1 2 "ARG_ALPHA", call 2 6 "ARG_BETA")
  ⟨1, if scenario == .rejected then "INVALID_REQUEST" else "completed", [], [a, b],
    [result a false "RESULT_ALPHA", result b true "RESULT_BETA"]⟩

/-- The original's batch: both IDs advertised by one assistant message, then both settled. -/
def batchLifecycle (t : RestartedTurn) : List CallLogAction :=
  t.calls.map (fun c => ⟨true, c.id⟩) ++ t.calls.map (fun c => ⟨false, c.id⟩)

def predictedCards (scenario : CallRestartScenario) :=
  (exampleJournals scenario).map fun journal => (recover journal).map View.cards

def restartSteps (scenario : CallRestartScenario) : List Json := Id.run do
  let [before, after] := exampleJournals scenario | return []
  let frame := fun (ts : List RestartedTurn) => Json.mkObj [
    ("ends", toJson (ts.map RestartedTurn.terminal)), ("effects", toJson ((ts.flatMap RestartedTurn.calls).map LoggedCall.arg)),
    ("rounds", toJson (ts.map fun t => 1 + t.calls.length).sum)]
  return List.replicate 5 (frame before) ++ (if scenario == .rejected then [frame after] else [])

end Unit32
