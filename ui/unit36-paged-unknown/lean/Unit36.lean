import Model
import Unit35
open Lean Unit31 Unit34 Unit35
open Model (LoggedCall LoggedResult)
namespace Unit36

/-- A durable start survives the crash even when it is absent from a browser page. -/
theorem repair_pending_start (a b x y : LoggedCall) (r : LoggedResult) (next : Nat)
    (distinct : key a ≠ key b) (first : key x = key a) (second : key y = key b)
    (settled : resultKey r = key a) :
    repair [x,y] [r] next [a,b] = [.appendResult (missing next b (some y))] := by
  simp [repair, first, second, settled, distinct]

theorem declaration_only_unknown (b y : LoggedCall) (next : Nat) (earlier : b.seq < next) :
    project [b] (missing next b (some y)) =
      ⟨⟨⟨b.turn, b.id, "error", ["unknown"]⟩, b.name⟩, [b.arg]⟩ := by
  rw [own_declaration_restores_head b _ rfl earlier]
  rfl

/-- For an unknown result the old head was resolved only through a loaded
    start. The repaired view also searches the declaration in the same step. -/
def unknownCard (fallback : Bool) (starts declarations : List LoggedCall) (r : LoggedResult) : Rendered :=
  pageCard starts (if fallback then declarations else []) r

theorem declaration_only_separates_card_policies (b y : LoggedCall) (next : Nat) (earlier : b.seq < next) :
    let r := missing next b (some y)
    unknownCard false [] [b] r = row r none ∧
    unknownCard true [] [b] r = row r (some b) := by
  exact ⟨rfl, own_declaration_restores_head b _ rfl earlier⟩

theorem history_preserves_both (a b y : LoggedCall) (r : LoggedResult) (next : Nat)
    (steps : a.step ≠ b.step) (first : key a = resultKey r)
    (early : a.seq < r.seq) (late : b.seq < next) :
    [project [a,b] r, project [a,b] (missing next b (some y))] =
      [row r (some a), ⟨⟨⟨b.turn, b.id, "error", ["unknown"]⟩, b.name⟩, [b.arg]⟩] := by
  have pick : belongsTo r a = true := by simp [belongsTo, first, early]
  rw [same_id_wrong_step_cannot_supply_head a (missing next b (some y)) steps [b],
      declaration_only_unknown b y next late]
  simp [project, List.find?, pick]

theorem recovery_never_replays (starts : List LoggedCall) (r : LoggedResult) (decls : List LoggedCall)
    (next : Nat) (c : LoggedCall) : .dispatch c ∉ repair starts [r] next decls :=
  recovery_never_dispatches starts [r] decls next c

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
/-- The unknown-result card consults declarations only with fallback enabled. -/
def sharedRefinement (starts decls : List LoggedCall) (r : LoggedResult) : Smh.FnRefinement
    (Model.effectiveHead (starts.find? (belongsTo r))) (fun allow => unknownCard allow starts decls r) where
  input := fun allow => if allow then decls.find? (belongsTo r) else none
  output := row r
  agrees := by
    intro x
    cases x <;> rfl

/-- For a recovered result a page can reveal a start and/or a declaration.
    Keep the two candidates independently; starts have display precedence. -/
def pageBoth (r : LoggedResult) : Smh.Machine (Option LoggedCall × Option LoggedCall)
    (List LoggedCall × List LoggedCall) :=
  ⟨(none,none),fun s p => ((Model.pageHead (belongsTo r)).step s.1 p.1,
    (Model.pageHead (belongsTo r)).step s.2 p.2)⟩

def unknownWindowRefinement (r : LoggedResult) : Smh.Refinement
    (⟨([],[]), fun s p => (p.1 ++ s.1,p.2 ++ s.2)⟩ :
      Smh.Machine (List LoggedCall × List LoggedCall) (List LoggedCall × List LoggedCall))
    (pageBoth r) where
  state window := (window.1.find? (belongsTo r),window.2.find? (belongsTo r))
  event := some
  init := rfl
  step s p := by simp [pageBoth, Model.pageHead, List.find?_append]

theorem paged_unknown_matches_full_render (r : LoggedResult) (pages : List (List LoggedCall × List LoggedCall)) :
    let window := pages.foldl (fun s p => (p.1 ++ s.1,p.2 ++ s.2)) ([],[])
    let heads := (pageBoth r).run pages
    unknownCard true window.1 window.2 r = row r (heads.1.or heads.2) := by
  have same := (unknownWindowRefinement r).run pages
  simpa [unknownWindowRefinement,unknownCard,pageCard,Model.effectiveHead,Smh.Machine.run,Smh.Machine.runFrom] using
    congrArg (fun (heads : Option LoggedCall × Option LoggedCall) => row r (heads.1.or heads.2)) same

def sessionTrace (k : Model.CardOccurrence) (r : LoggedResult) : Smh.Refinement Model.observedSession
    (pageBoth r) :=
  Model.observeUnit (unknownWindowRefinement r) (Model.onSurface k fun
    | .declarationPage rows => some ([],rows)
    | .startPage rows => some (rows,[])
    | _ => none)

def sessionPageHeads (k : Model.CardOccurrence) (r : LoggedResult) : Smh.Refinement
    (Model.sessionProtocol {} (fun e : Sum (List LoggedCall) (List LoggedCall) => match e with
      | .inl rows => .signal k (.startPage rows) | .inr rows => .signal k (.declarationPage rows)))
    (pageBoth r) where
  state s := ((s.surfaces k).starts.find? (belongsTo r),(s.surfaces k).declarations.find? (belongsTo r))
  event := fun e => some (match e with | .inl rows => (rows,[]) | .inr rows => ([],rows))
  init := rfl
  step s e := by
    cases e <;> simp [Model.sessionProtocol,Model.sessionStep,Model.surfaceStep,Model.putAt,pageBoth,Model.pageHead,List.find?_append]

theorem sessionPageHeadsMixed (k : Model.CardOccurrence) (r : LoggedResult) :
    (Model.surfaceSlice k).Tracks ((sessionPageHeads k r).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

private def sessionPageHeadsDecoder (k : Model.CardOccurrence) (r : LoggedResult) : Model.DecoderFor (sessionPageHeads k r) where
  read
    | .signal j (.declarationPage rows) => if j = k then some (.inr rows) else none
    | .signal j (.startPage rows) => if j = k then some (.inl rows) else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; cases x <;> simp

def sessionPageHeadsExecution (k : Model.CardOccurrence) (r : LoggedResult) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution (Model.surfaceSlice k) (sessionPageHeads k r) (sessionPageHeadsDecoder k r)) :=
  Model.protocolExecutionProjection (Model.surfaceSlice k) (sessionPageHeads k r) (sessionPageHeadsMixed k r) (sessionPageHeadsDecoder k r)

theorem unknownWindowRefinementInHost (r : LoggedResult) :
    Model.HostSubstitution (unknownWindowRefinement r) :=
  Model.substituteInHost _

theorem sessionPageHeadsInHost (k : Model.CardOccurrence) (r : LoggedResult) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionPageHeadsExecution k r)) :=
  Model.replayInHost _

end Unit36
