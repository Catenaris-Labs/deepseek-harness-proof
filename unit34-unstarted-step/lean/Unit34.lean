import Unit31
open Lean Unit31
namespace Unit34

/-- The same key describes an assistant declaration, a start, or a result in one session.
    A declaration's seq refers to assistant/message, a start's seq to tool/call. -/
def key (c : Call) := (c.turn, c.step, c.id)
def resultKey (r : Result) := (r.turn, r.step, r.payload.id)

def missing (next : Nat) (decl : Call) (started : Option Call) : Result :=
  match started with
  | none => ⟨next, decl.turn, decl.step, [], ⟨decl.id, true, ["notStarted"]⟩⟩
  | some c => ⟨next, decl.turn, decl.step, [c.seq], ⟨decl.id, true, ["unknown"]⟩⟩

inductive Action where
  | dispatch (c : Call)
  | appendResult (r : Result)
  deriving DecidableEq

def repair (starts : List Call) (results : List Result) (next : Nat) : List Call → List Action
  | [] => []
  | d :: ds =>
    if results.any (fun r => resultKey r == key d) then repair starts results next ds
    else
      let started := starts.find? (fun c => key c == key d)
      .appendResult (missing next d started) :: repair starts results (next + 1) ds

theorem declared_only_after_settlement (a b start : Call) (r : Result) (next : Nat)
    (distinct : key a ≠ key b) (started : key start = key a) (settled : resultKey r = key a) :
    repair [start] [r] next [a,b] = [.appendResult (missing next b none)] := by
  simp [repair, started, settled, distinct]

theorem repair_is_closed (a b start : Call) (r : Result) (next later : Nat)
    (settled : resultKey r = key a) :
    repair [start] [r, missing next b none] later [a,b] = [] := by
  have closed : resultKey (missing next b none) = key b := rfl
  simp [repair, settled, closed]

theorem recovery_never_dispatches (starts : List Call) (rs : List Result) (ds : List Call)
    (next : Nat) (c : Call) : .dispatch c ∉ repair starts rs next ds := by
  induction ds generalizing next with
  | nil => simp [repair]
  | cons d rest ih => simp only [repair]; split <;> simp [ih]

/-- The Web projection fills the tool name from the matching start. A result can have no start. -/
def withHead (starts : List Call) (d : Call) : Call :=
  { d with name := ((starts.find? (fun c => key c == key d)).map Call.name).getD "" }

def webCards (decls starts : List Call) (results : List Result) :=
  chatCards (decls.map (withHead starts)) results

theorem cards_after_recovery (a b start : Call) (r : Result) (next : Nat)
    (steps : a.step ≠ b.step) (distinct : key a ≠ key b)
    (started : key start = key a) (settled : resultKey r = key a) :
    webCards [a,b] [start] [r, missing next b none] =
      [card {a with name := start.name} r.payload, ⟨b.turn,"","error",b.id,["notStarted"]⟩] := by
  have ha : withHead [start] a = {a with name := start.name} := by simp [withHead, started]
  have hb : withHead [start] b = {b with name := ""} := by simp [withHead, started, distinct]
  simp only [webCards, List.map_cons, List.map_nil, ha, hb]
  exact step_reuse_renders_own_results _ _ r (missing next b none) steps settled rfl

structure Trace where
  declarations : List Call
  calls : List Call
  before : List Result
  lastSeq : Nat
  cold : List Result
  errorCodes : List String
  cards : List Card
  refreshed : List Card
  terminal : List String
  oldEffects : List String
  newEffects : List String
  deriving FromJson

def judge (id : String) (o : Trace) : Option String := Id.run do
  let [a,b] := o.declarations | return some "expected two declarations"
  let [start] := o.calls | return some "expected only the first start"
  let [r] := o.before | return some "expected one settled result"
  if a.turn != b.turn || a.step >= b.step || a.id != id || b.id != id ||
      a.name != "unit32_probe" || b.name != a.name || a.arg != "ARG_ALPHA" || b.arg != "ARG_FRESH" ||
      key start != key a || start.name != a.name || start.arg != a.arg ||
      !(a.seq < start.seq && start.seq < r.seq && r.seq < b.seq && b.seq <= o.lastSeq) then
    return some "wrong crash boundary"
  if resultKey r != key a || r.sources != [start.seq] || r.payload != ⟨id,false,["RESULT_ALPHA"]⟩ then
    return some "wrong first result"
  let plan := repair o.calls o.before (o.lastSeq + 1) o.declarations
  let results := o.before ++ plan.filterMap (fun | .appendResult x => some x | _ => none)
  if o.cold != results || o.errorCodes != ["","TOOL_NOT_STARTED"] then return some "wrong repaired history"
  if o.terminal != ["interrupted"] then return some "wrong terminal"
  let cards := webCards o.declarations o.calls results
  if o.cards != cards || o.refreshed != cards then return some "wrong restored cards"
  if o.oldEffects != [a.arg] || !o.newEffects.isEmpty then return some "unexpected tool execution"
  return none
end Unit34
