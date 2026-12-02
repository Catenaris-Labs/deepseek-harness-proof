import Model
import Unit34

/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean Unit31 Unit34

open Model (LoggedCall LoggedResult)

namespace Unit35

attribute [local simp] Model.effectiveHead

/-- Only finalized declarations in the loaded window and earlier than the result are eligible. -/
def belongsTo (r : LoggedResult) (c : LoggedCall) : Bool := key c == resultKey r && c.seq < r.seq

def row (r : LoggedResult) (c : Option LoggedCall) : Rendered :=
  ⟨⟨⟨r.turn, r.payload.id, if r.payload.failed then "error" else "ok", r.payload.values⟩,
    (c.map LoggedCall.name).getD ""⟩, (c.map LoggedCall.arg).toList⟩

def project (decls : List LoggedCall) (r : LoggedResult) := row r (decls.find? (belongsTo r))

/-- Derive the displayed head from events actually in the browser window.
    Prefer the in-window start; fall back to the matching declaration for
    recovered results. An earlier page changes only the available evidence. -/
def pageCard (starts decls : List LoggedCall) (r : LoggedResult) : Rendered :=
  row r (Model.effectiveHead (starts.find? (belongsTo r)) (decls.find? (belongsTo r)))

/-- A chronological window of events supplied to the browser. Ordinary
    results need a real start for their head. Only cold-recovery errors
    consult the finalized declaration when the start is outside the window. -/
inductive CardEvent
  | declare (call : LoggedCall)
  | start (call : LoggedCall)
  | finish (result : LoggedResult) (recovery : Option String)
  deriving FromJson

def windowCards (events : List CardEvent) : List Rendered :=
  let starts := events.filterMap fun | .start c => some c | _ => none
  let decls := events.filterMap fun | .declare c => some c | _ => none
  events.filterMap fun
    | .finish r code =>
      let fallback := code == some "TOOL_NOT_STARTED" || code == some "TOOL_OUTCOME_UNKNOWN"
      some (pageCard starts (if fallback then decls else []) r)
    | _ => none

/-- Newest page first, chronological records within a page. Emit all visible
    settled roots on opening and after every prepend, including empty views. -/
def windowSeries (visible : List CardEvent) : List (List CardEvent) → List (List Rendered)
  | [] => []
  | page :: rest =>
    let loaded := page ++ visible
    windowCards loaded :: windowSeries loaded rest

structure VisibleResult where
  declarations : List LoggedCall
  result : LoggedResult
  rendered : Rendered

/-- The old cache reused a step location with unchanged boundaries. The
    refreshed cache republishes the projection when the page extends the step. -/
def prependPage (republish : Bool) (s : VisibleResult) (older : List LoggedCall) : VisibleResult :=
  let loaded := older ++ s.declarations
  ⟨loaded, s.result, if republish then project loaded s.result else s.rendered⟩

structure CardWindow where
  declarations : List LoggedCall
  results : List LoggedResult
  cards : List Rendered
  deriving FromJson

abbrev UnstartedCardTrace := Model.PagedCardHistory CardWindow

def judge (id : Model.ToolCallId) (o : UnstartedCardTrace) : Option String := Id.run do
  let [a,b] := o.full.declarations | return some "missing declarations"
  let [r,s] := o.full.results | return some "missing results"
  if a.turn != b.turn || a.step >= b.step || a.id != id || b.id != id ||
      a.name != "unit35_first_probe" || b.name != "unit32_probe" ||
      a.arg != "ARG_ALPHA" || b.arg != "ARG_FRESH" || key a != resultKey r || key b != resultKey s ||
      !(a.seq < r.seq && r.seq < b.seq && b.seq < s.seq) then return some "wrong occurrences"
  if r.payload != ⟨id,false,["RESULT_ALPHA"]⟩ || s.payload != ⟨id,true,["notStarted"]⟩ ||
      !s.sources.isEmpty then return some "wrong outcomes"
  if !o.tail.declarations.isEmpty || o.tail.results != [s] then return some "opening window"
  if o.tail.cards != [project [] s] then return some "premature card head"
  if let some own := o.own then
    if own.declarations != [b] || own.results != [s] then return some "declaration window"
    if own.cards != [(prependPage true ⟨[], s, project [] s⟩ [b]).rendered] then return some "own declaration missing"
  if o.full.cards != [project [a,b] r, project [a,b] s] then return some "full history card mismatch"
  return none

structure PageScript where
  script : SplitScript
  split : Bool
  hideStart : Bool
  deriving FromJson

/-- The pages the browser loads, newest first, and, for a split, the pages of the Host's
unmodified snapshot reloaded afterwards. -/
def pagePlan (i : PageScript) : List (List CardEvent) × List (List CardEvent) := Id.run do
  let (decls, starts, first) := scriptedPrefix i.script
  let [a,b] := decls | return ([], [])
  let prior := [CardEvent.declare a] ++ (starts.take 1).map CardEvent.start ++ [.finish first none]
  let started := starts[1]?
  let result := missing 5 b started
  let code := if started.isSome then "TOOL_OUTCOME_UNKNOWN" else "TOOL_NOT_STARTED"
  let endPage := [CardEvent.finish result (some code)]
  let headPage := [CardEvent.declare b] ++ started.toList.map CardEvent.start
  let offered := if i.hideStart then [CardEvent.declare b] else headPage
  let pages := if i.split then [endPage, offered, prior] else [endPage, prior ++ headPage]
  return (pages, if i.split then [headPage ++ endPage, prior] else [])

/-- The fork's cards at each paging stage. -/
def browserPages (i : PageScript) : List (List Rendered) :=
  windowSeries [] (pagePlan i).1 ++ windowSeries [] (pagePlan i).2

end Unit35
