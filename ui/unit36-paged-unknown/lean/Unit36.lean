import Unit35
open Lean Unit31 Unit34 Unit35
namespace Unit36

/-- A durable start survives the crash even when it is absent from a browser page. -/
theorem repair_pending_start (a b x y : Call) (r : Result) (next : Nat)
    (distinct : key a ≠ key b) (first : key x = key a) (second : key y = key b)
    (settled : resultKey r = key a) :
    repair [x,y] [r] next [a,b] = [.appendResult (missing next b (some y))] := by
  simp [repair, first, second, settled, distinct]

theorem declaration_only_unknown (b y : Call) (next : Nat) (earlier : b.seq < next) :
    project [b] (missing next b (some y)) =
      ⟨⟨b.turn, b.name, "error", b.id, ["unknown"]⟩, [b.arg]⟩ := by
  rw [own_declaration_restores_head b _ rfl earlier]
  rfl

/-- For an unknown result the old head was resolved only through a loaded
    start. The repaired view also searches the declaration in the same step. -/
def unknownCard (fallback : Bool) (starts declarations : List Call) (r : Result) : Rendered :=
  pageCard starts (if fallback then declarations else []) r

theorem declaration_only_separates_card_policies (b y : Call) (next : Nat) (earlier : b.seq < next) :
    let r := missing next b (some y)
    unknownCard false [] [b] r = row r none ∧
    unknownCard true [] [b] r = row r (some b) := by
  exact ⟨rfl, own_declaration_restores_head b _ rfl earlier⟩

theorem history_preserves_both (a b y : Call) (r : Result) (next : Nat)
    (steps : a.step ≠ b.step) (first : key a = resultKey r)
    (early : a.seq < r.seq) (late : b.seq < next) :
    [project [a,b] r, project [a,b] (missing next b (some y))] =
      [row r (some a), ⟨⟨b.turn, b.name, "error", b.id, ["unknown"]⟩, [b.arg]⟩] := by
  have pick : belongsTo r a = true := by simp [belongsTo, first, early]
  rw [same_id_wrong_step_cannot_supply_head a (missing next b (some y)) steps [b],
      declaration_only_unknown b y next late]
  simp [project, List.find?, pick]

theorem recovery_never_replays (starts : List Call) (r : Result) (decls : List Call)
    (next : Nat) (c : Call) : .dispatch c ∉ repair starts [r] next decls :=
  recovery_never_dispatches starts [r] decls next c

structure PageView extends Window where
  calls : List Call
  deriving FromJson

structure Trace where
  mode : String
  tail : PageView
  own : Option PageView
  full : PageView
  naturalCards : Option (List Rendered)
  refreshed : List Rendered
  calls : List Call
  before : List Result
  lastSeq : Nat
  errorCodes : List String
  terminal : List String
  oldEffects : List String
  newEffects : List String
  deriving FromJson

def judge (id : String) (o : Trace) : Option String := Id.run do
  let [a,b] := o.full.declarations | return some "missing declarations"
  let [x,y] := o.calls | return some "missing durable starts"
  let [r] := o.before | return some "wrong durable results"
  if a.turn != b.turn || a.step >= b.step || a.id != id || b.id != id ||
      a.name != "unit36_first_probe" || b.name != "unit32_probe" ||
      a.arg != "ARG_ALPHA" || b.arg != "ARG_FRESH" ||
      key x != key a || key y != key b || x.name != a.name || y.name != b.name ||
      x.arg != a.arg || y.arg != b.arg ||
      !(a.seq < x.seq && x.seq < r.seq && r.seq < b.seq && b.seq < y.seq && y.seq <= o.lastSeq) ||
      r.sources != [x.seq] || resultKey r != key a || r.payload != ⟨id,false,["RESULT_ALPHA"]⟩ then
    return some "wrong crash boundary"
  let s := missing (o.lastSeq + 1) b (some y)
  if o.full.results != [r,s] || o.errorCodes != ["","TOOL_OUTCOME_UNKNOWN"] ||
      o.terminal != ["interrupted"] then return some "wrong recovery"
  if o.oldEffects != [a.arg,b.arg] || !o.newEffects.isEmpty then return some "wrong executions"
  let second := unknownCard true [y] [b] s
  let full := fun starts => [pageCard starts [a,b] r, pageCard starts [a,b] s]
  if o.refreshed != full [x,y] then return some "wrong refreshed cards"
  if o.tail.declarations != [] || o.tail.calls != [] || o.tail.results != [s] ||
      o.tail.cards != [pageCard [] [] s] then return some "wrong opening window"
  if o.mode == "together" then
    if o.own.isSome || o.naturalCards.isSome then return some "unexpected middle page"
  else
    if o.mode != "separate" && o.mode != "declaration-only" then return some "unknown mode"
    let some own := o.own | return some "missing middle page"
    if own.declarations != [b] || own.results != [s] ||
        own.calls != (if o.mode == "separate" then [y] else []) then return some "wrong middle events"
    if o.naturalCards != some [second] then return some "wrong native snapshot"
    if own.cards != [unknownCard true own.calls [b] s] then return some "wrong declaration card"
  if o.full.calls != (if o.mode == "declaration-only" then [x] else [x,y]) then return some "wrong loaded starts"
  if o.full.cards != full o.full.calls then return some "wrong full history cards"
  return none
end Unit36
