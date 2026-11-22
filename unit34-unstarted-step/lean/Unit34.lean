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

/-- Input d is a loaded, finalized declaration. A matching start takes precedence. -/
def headFor (starts : List Call) (d : Call) : Call :=
  (starts.find? (fun c => key c == key d)).getD d

theorem head_for_started (start d : Call) (h : key start = key d) :
    headFor [start] d = start := by simp [headFor, h]

theorem head_for_unstarted (start d : Call) (h : key start ≠ key d) :
    headFor [start] d = d := by simp [headFor, h]

structure Rendered extends Card where
  args : List String
  deriving FromJson, DecidableEq

/-- Join each occurrence to its own result and include the observed argument marker in its row. -/
def webCards (decls starts : List Call) (results : List Result) : List Rendered :=
  let index := results.foldl writeResult (fun _ => none)
  decls.filterMap fun d =>
    let head := headFor starts d
    (index (key d)).map fun p => ⟨card head p, [head.arg]⟩

theorem cards_after_recovery (a b start : Call) (r : Result) (next : Nat)
    (distinct : key a ≠ key b) (started : key start = key a) (settled : resultKey r = key a) :
    webCards [a,b] [start] [r, missing next b none] =
      [⟨card start r.payload, [start.arg]⟩, ⟨⟨b.turn,b.name,"error",b.id,["notStarted"]⟩,[b.arg]⟩] := by
  have other : key start ≠ key b := started ▸ distinct
  have hr : stepKey r.turn r.step r.payload.id = key a := settled
  have hb : stepKey (missing next b none).turn (missing next b none).step
      (missing next b none).payload.id = key b := rfl
  simp [webCards, List.filterMap, writeResult, hr, hb, distinct, head_for_started _ _ started,
    head_for_unstarted _ _ other]
  rfl

structure Trace where
  declarations : List Call
  calls : List Call
  before : List Result
  lastSeq : Nat
  cold : List Result
  errorCodes : List String
  cards : List Rendered
  refreshed : List Rendered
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
