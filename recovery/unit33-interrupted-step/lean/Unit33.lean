import Unit31
open Lean Unit31
namespace Unit33

def unknown (next : Nat) (c : Call) : Result :=
  ⟨next, c.turn, c.step, [c.seq], ⟨c.id, true, ["unknown"]⟩⟩

inductive Action where
  | dispatch (call : Call)
  | appendResult (r : Result)
  deriving DecidableEq

/-- Repair only durable starts. A call's log sequence identifies its occurrence within a session. -/
def plan (known : List Result) (next : Nat) : List Call → List Action
  | [] => []
  | c :: cs =>
    if known.any (fun r => r.sources == [c.seq]) then plan known next cs
    else .appendResult (unknown next c) :: plan known (next + 1) cs

theorem no_automatic_dispatch (rs : List Result) (next : Nat) (cs : List Call) (c : Call) :
    .dispatch c ∉ plan rs next cs := by
  induction cs generalizing next with
  | nil => simp [plan]
  | cons a rest ih => simp only [plan]; split <;> simp [ih]

theorem pending_second_only (a b : Call) (r : Result) (next : Nat)
    (distinct : a.seq ≠ b.seq) (source : r.sources = [a.seq]) :
    plan [r] next [a,b] = [.appendResult (unknown next b)] := by
  simp [plan, source, distinct]

theorem recovered_pair_is_closed (a b : Call) (r : Result) (next later : Nat)
    (source : r.sources = [a.seq]) :
    plan [r, unknown next b] later [a,b] = [] := by
  simp [plan, source, unknown]

theorem recovery_preserves_both_cards (a b : Call) (r : Result) (next : Nat)
    (steps : a.step ≠ b.step)
    (key : (r.turn,r.step,r.payload.id) = (a.turn,a.step,a.id)) :
    chatCards [a,b] [r, unknown next b] =
      [card a r.payload, ⟨b.turn,b.name,"error",b.id,["unknown"]⟩] := by
  exact step_reuse_renders_own_results a b r (unknown next b) steps key rfl

/-- Independently of completion order and of any reused model call ID, each
    planned repair points to a durable start for which no result was known. -/
theorem every_planned_unknown_has_unsettled_source (known : List Result) (starts : List Call)
    (next : Nat) (r : Result) (emitted : .appendResult r ∈ plan known next starts) :
    ∃ c ∈ starts, r.sources = [c.seq] ∧ r.payload.id = c.id ∧
      (∀ old ∈ known, old.sources ≠ [c.seq]) := by
  induction starts generalizing next with
  | nil => simp [plan] at emitted
  | cons c rest ih =>
    simp only [plan] at emitted
    split at emitted
    · obtain ⟨d, hd, props⟩ := ih _ emitted
      exact ⟨d, List.mem_cons_of_mem _ hd, props⟩
    · rename_i unsettled
      rcases List.mem_cons.mp emitted with head | tail
      · cases head
        exact ⟨c, by simp, rfl, rfl, by simpa using unsettled⟩
      · obtain ⟨d, hd, props⟩ := ih _ tail
        exact ⟨d, List.mem_cons_of_mem _ hd, props⟩

def scriptedCards (s : SplitScript) : List (Card × List String) :=
  let (_, starts, settled) := scriptedPrefix s
  let results := settled :: (plan [settled] 5 starts).filterMap
    (fun | .appendResult r => some r | _ => none)
  results.filterMap fun r => (owner starts r.sources).map fun c => (card c r.payload, [c.arg])

structure Trace where
  calls : List Call
  before : List Result
  lastSeq : Nat
  cold : List Result
  cards : List Card
  refreshed : List Card
  /-- Each row comes from the external effect file, filtered to new Host PIDs. -/
  newEffects : List String
  terminal : List String
  deriving FromJson

def judge (id : String) (o : Trace) : Option String := Id.run do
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
