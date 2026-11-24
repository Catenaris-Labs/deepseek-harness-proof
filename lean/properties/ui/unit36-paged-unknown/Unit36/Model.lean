import Model
import Unit35

/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean Unit31 Unit34 Unit35

open Model (LoggedCall LoggedResult)

namespace Unit36

/-- For an unknown result the old head was resolved only through a loaded
    start. The repaired view also searches the declaration in the same step. -/
def unknownCard (fallback : Bool) (starts declarations : List LoggedCall) (r : LoggedResult) : Rendered :=
  pageCard starts (if fallback then declarations else []) r

structure PageView extends CardWindow where
  calls : List LoggedCall
  deriving FromJson

structure UnknownCardTrace extends Model.PagedCardHistory PageView, Model.ToolCrashObservation where
  mode : String
  naturalCards : Option (List Rendered)
  refreshed : List Rendered
  errorCodes : List String
  oldEffects : List String
  deriving FromJson

def judge (id : Model.ToolCallId) (o : UnknownCardTrace) : Option String := Id.run do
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

/-- For a recovered result a page can reveal a start and/or a declaration.
    Keep the two candidates independently; starts have display precedence. -/
def pageBoth (r : LoggedResult) : Smh.Machine (Option LoggedCall × Option LoggedCall)
    (List LoggedCall × List LoggedCall) :=
  ⟨(none,none),fun s p => ((Model.pageHead (belongsTo r)).step s.1 p.1,
    (Model.pageHead (belongsTo r)).step s.2 p.2)⟩

end Unit36
