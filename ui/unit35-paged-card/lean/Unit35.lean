import Model
import Unit34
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

theorem result_only_has_no_head (r : LoggedResult) : project [] r = row r none := rfl

theorem prepend_unrelated (older loaded : List LoggedCall) (r : LoggedResult)
    (h : ∀ c ∈ older, belongsTo r c = false) :
    project (older ++ loaded) r = project loaded r := by
  induction older with
  | nil => rfl
  | cons c cs ih =>
    have no := h c (by simp)
    have rest : ∀ v ∈ cs, belongsTo r v = false := fun v hv => h v (by simp [hv])
    simpa [project, List.find?, no] using ih rest

theorem own_declaration_restores_head (c : LoggedCall) (r : LoggedResult)
    (same : key c = resultKey r) (earlier : c.seq < r.seq) :
    project [c] r = row r (some c) := by simp [project, belongsTo, same, earlier]

theorem same_id_wrong_step_cannot_supply_head (a : LoggedCall) (r : LoggedResult) (steps : a.step ≠ r.step)
    (loaded : List LoggedCall) : project (a :: loaded) r = project loaded r := by
  have diff : key a ≠ resultKey r := by
    intro h
    exact steps (congrArg (fun x => x.2.1) h)
  have no : belongsTo r a = false := by simp [belongsTo, beq_eq_false_iff_ne.mpr diff]
  simp [project, List.find?, no]

/-- Derive the displayed head from events actually in the browser window.
    Prefer the in-window start; fall back to the matching declaration for
    recovered results. An earlier page changes only the available evidence. -/
def pageCard (starts decls : List LoggedCall) (r : LoggedResult) : Rendered :=
  row r (Model.effectiveHead (starts.find? (belongsTo r)) (decls.find? (belongsTo r)))

theorem page_without_start (decls : List LoggedCall) (r : LoggedResult) :
    pageCard [] decls r = project decls r := rfl

theorem visible_start_outranks_declaration (c : LoggedCall) (starts decls : List LoggedCall) (r : LoggedResult)
    (matchStart : belongsTo r c) : pageCard (c :: starts) decls r = row r (some c) := by
  simp [pageCard, List.find?, matchStart]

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

theorem declaration_fallback_requires_recovery (d : LoggedCall) (r : LoggedResult)
    (same : key d = resultKey r) (early : d.seq < r.seq) :
    windowCards [.declare d, .finish r none] = [row r none] ∧
    windowCards [.declare d, .finish r (some "TOOL_OUTCOME_UNKNOWN")] = [row r (some d)] := by
  simpa [windowCards, page_without_start, result_only_has_no_head] using
    (show project [] r = row r none ∧ project [d] r = row r (some d) from
      ⟨rfl, own_declaration_restores_head d r same early⟩)

structure VisibleResult where
  declarations : List LoggedCall
  result : LoggedResult
  rendered : Rendered

/-- The old cache reused a step location with unchanged boundaries. The
    refreshed cache republishes the projection when the page extends the step. -/
def prependPage (republish : Bool) (s : VisibleResult) (older : List LoggedCall) : VisibleResult :=
  let loaded := older ++ s.declarations
  ⟨loaded, s.result, if republish then project loaded s.result else s.rendered⟩

theorem loading_pages_equals_loading_them_together (pages : List (List LoggedCall)) (s : VisibleResult)
    (initial : s.rendered = project s.declarations s.result) :
    let final := pages.foldl (prependPage true) s
    final.rendered = project (pages.reverse.flatten ++ s.declarations) s.result := by
  induction pages generalizing s with
  | nil => simpa using initial
  | cons p ps ih =>
    simpa [List.reverse_cons, List.flatten_append, prependPage, List.append_assoc] using
      ih (prependPage true s p) rfl

theorem declaration_needs_republication (d : LoggedCall) (r : LoggedResult)
    (same : key d = resultKey r) (early : d.seq < r.seq) :
    let s : VisibleResult := ⟨[], r, project [] r⟩
    (prependPage false s [d]).rendered = row r none ∧
    (prependPage true s [d]).rendered = row r (some d) := by
  exact ⟨rfl, own_declaration_restores_head d r same early⟩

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

def browserPages (i : PageScript) : List (List Rendered) := Id.run do
  let (decls, starts, first) := scriptedPrefix i.script
  let [a,b] := decls | return []
  let prior := [CardEvent.declare a] ++ (starts.take 1).map CardEvent.start ++ [.finish first none]
  let started := starts[1]?
  let result := missing 5 b started
  let code := if started.isSome then "TOOL_OUTCOME_UNKNOWN" else "TOOL_NOT_STARTED"
  let endPage := [CardEvent.finish result (some code)]
  let headPage := [CardEvent.declare b] ++ started.toList.map CardEvent.start
  let offered := if i.hideStart then [CardEvent.declare b] else headPage
  let pages := if i.split then [endPage, offered, prior] else [endPage, prior ++ headPage]
  let native := if i.split then windowSeries [] [headPage ++ endPage, prior] else []
  return windowSeries [] pages ++ native

/-- Project a full history to the matching declaration. The incremental machine
    retains only one candidate while the browser model keeps every loaded page. -/
def pagedHeadRefinement (r : LoggedResult) : Smh.Refinement
    (⟨[],fun loaded page => page ++ loaded⟩ : Smh.Machine (List LoggedCall) (List LoggedCall))
    (Model.pageHead (belongsTo r)) where
  state loaded := loaded.find? (belongsTo r)
  event := some
  init := rfl
  step loaded page := by simp [Model.pageHead, List.find?_append]

theorem paged_head_renders_after_every_prepend (r : LoggedResult) (pages : List (List LoggedCall)) :
    row r ((Model.pageHead (belongsTo r)).run pages) =
      project (pages.foldl (fun loaded page => page ++ loaded) []) r := by
  have h := (pagedHeadRefinement r).run pages
  simpa [pagedHeadRefinement, Smh.Machine.run, Smh.Machine.runFrom, project] using congrArg (row r) h.symm

def sessionTrace (k : Model.CardOccurrence) (r : LoggedResult) : Smh.Refinement Model.observedSession
    (Model.pageHead (belongsTo r)) :=
  Model.observeUnit (pagedHeadRefinement r) (Model.onSurface k fun
    | .declarationPage rows => some rows
    | _ => none)

def pageIntervals (k : Model.CardOccurrence) (first next : Nat) : Smh.Refinement Model.observedSession
    (Model.windowBounds (first,next)) :=
  Model.observeSession _ (Model.onSurface k fun
    | .page edge n rows => some ⟨edge,n,rows.length⟩
    | _ => none)

def sessionDeclaration (k : Model.CardOccurrence) (r : LoggedResult) : Smh.Refinement
    (Model.sessionProtocol {} (fun rows => .signal k (.declarationPage rows)))
    (Model.pageHead (belongsTo r)) where
  state s := (s.surfaces k).declarations.find? (belongsTo r)
  event := some
  init := rfl
  step s e := by
    simp [Model.sessionProtocol,Model.sessionStep,Model.surfaceStep,Model.putAt,Model.pageHead,List.find?_append]

theorem sessionDeclarationMixed (k : Model.CardOccurrence) (r : LoggedResult) :
    (Model.surfaceSlice k).Tracks ((sessionDeclaration k r).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

private def sessionDeclarationDecoder (k : Model.CardOccurrence) (r : LoggedResult) : Model.DecoderFor (sessionDeclaration k r) where
  read
    | .signal j (.declarationPage val) => if j = k then some val else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; simp

def sessionDeclarationExecution (k : Model.CardOccurrence) (r : LoggedResult) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution (Model.surfaceSlice k) (sessionDeclaration k r) (sessionDeclarationDecoder k r)) :=
  Model.protocolExecutionProjection (Model.surfaceSlice k) (sessionDeclaration k r) (sessionDeclarationMixed k r) (sessionDeclarationDecoder k r)

theorem pagedHeadRefinementInHost (r : LoggedResult) :
    Model.HostSubstitution (pagedHeadRefinement r) :=
  Model.substituteInHost _

theorem sessionDeclarationInHost (k : Model.CardOccurrence) (r : LoggedResult) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionDeclarationExecution k r)) :=
  Model.replayInHost _

end Unit35
