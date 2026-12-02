import Model
import Unit31

/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean Unit31

open Model (LoggedCall LoggedResult)

namespace Unit33

attribute [local simp] Model.missingToolResult

def unknown (next : Nat) (c : LoggedCall) : LoggedResult :=
  let (reason,sources) := Model.missingToolResult (some c.seq)
  ⟨next, c.turn, c.step, sources, ⟨c.id, true, [reason]⟩⟩

/-- Repair only durable starts. A call's log sequence identifies its occurrence within a session. -/
def plan (known : List LoggedResult) (next : Nat) : List LoggedCall → List (Model.RepairAction LoggedCall LoggedResult)
  | [] => []
  | c :: cs =>
    if known.any (fun r => r.sources == [c.seq]) then plan known next cs
    else .appendResult (unknown next c) :: plan known (next + 1) cs

/-- The cold log after the crash: the scripted prefix and the results recovery appended. -/
def coldResults (s : SplitScript) : List LoggedResult :=
  let (_, starts, settled) := scriptedPrefix s
  settled :: (plan [settled] 5 starts).filterMap (fun | .appendResult r => some r | _ => none)

/-- The cards the original Chat view shows for the cold log (`Unit31.OriginalChat`). -/
def originalCards (s : SplitScript) : List (Card × List String) :=
  let (decls, starts, _) := scriptedPrefix s
  OriginalChat.logCards decls starts (coldResults s)

/-- The fork's cards: each result joined to its own start by the source edge. -/
def scriptedCards (s : SplitScript) : List (Card × List String) :=
  let (_, starts, _) := scriptedPrefix s
  (coldResults s).filterMap fun r => (owner starts r.sources).map fun c => (card c r.payload, [c.arg])

structure InterruptedStepTrace extends Model.ToolCrashObservation where
  cold : List LoggedResult
  cards : List Card
  refreshed : List Card
  deriving FromJson

def judge (id : Model.ToolCallId) (o : InterruptedStepTrace) : Option String := Id.run do
  let [a,b] := o.calls | return some "expected two starts"
  let [r] := o.before | return some "expected one persisted result"
  if a.id != id || b.id != id || a.turn != b.turn || a.step >= b.step ||
      a.name != b.name || a.name != "unit32_probe" || a.arg != "ARG_ALPHA" || b.arg != "ARG_FRESH" ||
      !(a.seq < r.seq && r.seq < b.seq && b.seq <= o.lastSeq) then return some "wrong crash boundary"
  if r.sources != [a.seq] || r.turn != a.turn || r.step != a.step ||
      r.payload != ⟨id,false,["RESULT_ALPHA"]⟩ then return some "wrong first result"
  let actions := plan o.before (o.lastSeq + 1) o.calls
  let expected := o.before ++ actions.filterMap (fun | .appendResult x => some x | _ => none)
  if o.cold != expected then return some "wrong repaired history"
  if o.terminal != ["interrupted"] then return some "wrong terminal"
  let views := chatCards o.calls expected
  if o.cards != views || o.refreshed != views then return some "wrong restored cards"
  if !o.newEffects.isEmpty then return some "tool replayed"
  return none

end Unit33
