import Model
import Unit31

/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean Unit31

open Model (LoggedCall LoggedResult)

namespace Unit34

/-- The same key describes an assistant declaration, a start, or a result in one session.
    A declaration's seq refers to assistant/message, a start's seq to tool/call. -/
def key (c : LoggedCall) := (c.turn, c.step, c.id)

def resultKey (r : LoggedResult) := (r.turn, r.step, r.payload.id)

def missing (next : Nat) (decl : LoggedCall) (started : Option LoggedCall) : LoggedResult :=
  match started with
  | none => ⟨next, decl.turn, decl.step, [], ⟨decl.id, true, ["notStarted"]⟩⟩
  | some c => ⟨next, decl.turn, decl.step, [c.seq], ⟨decl.id, true, ["unknown"]⟩⟩

def repair (starts : List LoggedCall) (results : List LoggedResult) (next : Nat) : List LoggedCall → List (Model.RepairAction LoggedCall LoggedResult)
  | [] => []
  | d :: ds =>
    if results.any (fun r => resultKey r == key d) then repair starts results next ds
    else
      let started := starts.find? (fun c => key c == key d)
      .appendResult (missing next d started) :: repair starts results (next + 1) ds

/-- Input d is a loaded, finalized declaration. A matching start takes precedence. -/
def headFor (starts : List LoggedCall) (d : LoggedCall) : LoggedCall :=
  (starts.find? (fun c => key c == key d)).getD d

structure Rendered extends Card where
  args : List String
  deriving FromJson, ToJson, DecidableEq

/-- Join each occurrence to its own result and include the observed argument marker in its row. -/
def webCards (decls starts : List LoggedCall) (results : List LoggedResult) : List Rendered :=
  let index := results.foldl writeResult (fun _ => none)
  decls.filterMap fun d =>
    let head := headFor starts d
    (index (key d)).map fun p => ⟨card head p, [head.arg]⟩

/-- Full cold history can contain a declaration without a start. Project just
    the tool head for one invocation, after the UI has identified its slot. -/
def coldHead (useDeclaration : Bool) (starts : List LoggedCall) (d : LoggedCall) : Option LoggedCall :=
  (starts.find? (fun c => key c == key d)).or (if useDeclaration then some d else none)

/-- The cold log after the crash: the settled result and the results recovery appended. -/
def coldResults (s : SplitScript) : List LoggedResult :=
  let (decls, starts, settled) := scriptedPrefix s
  settled :: (repair starts [settled] 5 decls).filterMap (fun | .appendResult r => some r | _ => none)

/-- The cards the original Chat view shows for the cold log (`Unit31.OriginalChat`). -/
def originalCards (s : SplitScript) : List (Card × List String) :=
  let (decls, starts, _) := scriptedPrefix s
  OriginalChat.logCards decls starts (coldResults s)

/-- The fork's cards: one per declaration, headed by its own start or declaration. -/
def scriptedCards (s : SplitScript) : List (Card × List String) :=
  let (decls, starts, _) := scriptedPrefix s
  (webCards decls starts (coldResults s)).map fun r => (r.toCard, r.args)

structure UnstartedStepTrace extends Model.ToolCrashObservation where
  declarations : List LoggedCall
  cold : List LoggedResult
  errorCodes : List String
  cards : List Rendered
  refreshed : List Rendered
  oldEffects : List String
  deriving FromJson

def judge (id : Model.ToolCallId) (o : UnstartedStepTrace) : Option String := Id.run do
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

structure JournalCut where
  declarations : List LoggedCall
  starts : List LoggedCall
  settled : List LoggedResult
  next : Model.JournalSeq
  deriving FromJson

structure RepairedRow where
  seq : Model.JournalSeq
  turn : Model.TurnNumber
  step : Nat
  id : Model.ToolCallId
  sources : List Model.JournalSeq
  code : Model.ToolErrorCode
  deriving ToJson

/-- Preserve the occurrence and source edge of each synthesized result. -/
def repairedRows (cut : JournalCut) : List RepairedRow :=
  (repair cut.starts cut.settled cut.next cut.declarations).filterMap fun
    | .dispatch _ => none
    | .appendResult r => some ⟨r.seq, r.turn, r.step, r.payload.id, r.sources,
        if r.payload.values == ["unknown"] then "TOOL_OUTCOME_UNKNOWN" else "TOOL_NOT_STARTED"⟩

/-- The fork boundary is inclusive. The child owns the end-seed marker and
    its synthetic results; later starts/results in the parent are invisible. -/
structure ForkInput where
  declarations : List LoggedCall
  starts : List LoggedCall
  settled : List LoggedResult
  boundary : Model.JournalSeq
  deriving FromJson

def forkCut (i : ForkInput) : JournalCut :=
  ⟨i.declarations.filter (·.seq ≤ i.boundary), i.starts.filter (·.seq ≤ i.boundary),
   i.settled.filter (·.seq ≤ i.boundary), i.boundary + 2⟩

/-- The child's cards: `forkCards` (the original's Chat view, `Unit31.OriginalChat`) or
`webCards` (the fork's) over the cut and the results the seed appends. -/
def forkCards (v : Bool) (i : ForkInput) : List (Card × List String) :=
  let c := forkCut i
  let appended := (repair c.starts c.settled c.next c.declarations).filterMap fun
    | .appendResult r => some r
    | .dispatch _ => none
  if v then (webCards c.declarations c.starts (c.settled ++ appended)).map fun r => (r.toCard, r.args)
  else OriginalChat.logCards c.declarations c.starts (c.settled ++ appended)

/-- The fork view of the original (`fixed := false`) or the fork (`fixed := true`). -/
def forkViewOf (fixed : Bool) (i : ForkInput) : Json :=
  let cards := (forkCards fixed i).map fun (r, args) =>
    Json.arr #[toJson r.id, toJson r.name, toJson args, toJson r.state,
      toJson (if r.state == "error" then [] else r.values)]
  Json.mkObj [("marker", toJson (i.boundary + 1)), ("repairs", toJson (repairedRows (forkCut i))), ("cards", toJson cards)]

def forkView := forkViewOf false

inductive CardCutOp | start (k : Model.CardOccurrence) (head : Model.CallHead) | restart

def cardCutInput : CardCutOp → Model.SessionOp
  | .start k h => .start k h | .restart => .restart

structure HeaderEvidence where
  declared : Model.CallHead
  start : Option Model.CallHead
  result : Option Model.CardEnd
  running : Bool

def headerEvidence (slot : Model.RunSlot) : HeaderEvidence :=
  ⟨slot.declared, slot.started, slot.result, decide (slot.phase = .running)⟩

/-- Keep only what the UI can use from this occurrence's durable declaration,
    first start, and closer. A repeated cold open cannot replace an old outcome. -/
def headerMachine (initial : Option HeaderEvidence) : Smh.Machine (Option HeaderEvidence) (Option Model.CallHead) where
  init := initial
  step s op := s.map fun h => match op with
    | some head => if h.running && h.result.isNone then {h with start := h.start.or (some head)} else h
    | none => {h with running := false, result := h.result.or (some (if h.start.isSome then .unknown else .notStarted))}

end Unit34
