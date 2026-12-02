import Unit35.Model

/-! The original `2e39e70` conversation assembler and tool card, as the model of the code
under test. `windowSeries` (in `Model.lean`) is the fork `254a15c`, the `fixed` variant.

Written from the original sources:
- `ui-chat/src/client/conversation-nodes/tool.ts`, `toolDefinition.match`: only a
  `tool/call` (role `start`) and an appended `tool/result` (role `update`) reach a tool
  Context; a durable declaration (`assistant/message`) does not.
- `ui-conversation/src/client/conversation/assembler.ts`, `acceptMatch`: one Context per
  call ID (`conversationContextKey(kind, id)`, or the latest Context of the kind when it has
  the same ID), whatever its turn and step. A start arriving after an update of a Context
  without a start throws "received an update before its start Match"; on a prepend,
  `replayContext` throws the same when the merged matches do not begin with the start.
- `tool.ts` `start`/`update`: a `tool/call` replaces the head (`rootCall`); a `tool/result`
  takes the running head, or none when the previous root is already a result
  (`rootResult`). A Context without a start renders from its first result with no head
  (`fallbackState`).
- `buildViewNode` and `contextLocation`: the card sits at the start's location and seq, or,
  without a start, at its result. -/

open Lean Unit31 Unit34
open Model (LoggedCall LoggedResult)

namespace Unit35.Original

/-- The call ID a tool Context matches on, for the events that reach one. -/
def matchId : CardEvent → Option Model.ToolCallId
  | .start c => some c.id
  | .finish r _ => some r.payload.id
  | .declare _ => none

def eventSeq : CardEvent → Nat
  | .start c => c.seq
  | .finish r _ => r.seq
  | .declare c => c.seq

/-- The card a result renders with an optional head, at turn `turn`. -/
def render (turn : Nat) (head : Option LoggedCall) (r : LoggedResult) : Rendered :=
  ⟨⟨⟨turn, r.payload.id, if r.payload.failed then "error" else "ok", r.payload.values⟩,
    (head.map LoggedCall.name).getD ""⟩, (head.map LoggedCall.arg).toList⟩

/-- The tool root after a match: `none`, a running head, or a result with the head it took. -/
inductive Root | none | running (head : LoggedCall) | result (head : Option LoggedCall) (r : LoggedResult)

def apply : Root → CardEvent → Root
  | _, .start c => .running c
  | .running h, .finish r _ => .result (some h) r
  | _, .finish r _ => .result none r
  | root, .declare _ => root

/-- One Context's card (with its anchor seq), from its matches in seq order. -/
def contextCard (ms : List CardEvent) : Except String (Option (Nat × Rendered)) :=
  match ms with
  | [] => .ok none
  | (.start first) :: rest =>
    match rest.foldl apply (.running first) with
    | .result head r => .ok (some (first.seq, render first.turn head r))
    | _ => .ok none
  | m :: rest =>
    let finishes := (m :: rest).filterMap fun | .finish r _ => some r | _ => none
    if (m :: rest).any (fun | .start _ => true | _ => false) then
      .error "Error"
    else match finishes with
      | r :: _ => .ok (some (r.seq, render r.turn none r))
      | [] => .ok none

/-- Insert by anchor, after equal anchors (a stable insertion sort, structural so the kernel can run it). -/
def insertByAnchor (c : Nat × Rendered) : List (Nat × Rendered) → List (Nat × Rendered)
  | [] => [c]
  | d :: ds => if c.1 < d.1 then c :: d :: ds else d :: insertByAnchor c ds

/-- The cards of one loaded window (events in seq order), ordered by anchor. -/
def windowCards (events : List CardEvent) : Except String (List Rendered) := do
  let ids := (events.filterMap matchId).eraseDups
  let mut cards : List (Nat × Rendered) := []
  for id in ids do
    match ← contextCard (events.filter (matchId · == some id)) with
    | some c => cards := cards ++ [c]
    | none => pure ()
  return (cards.foldl (fun acc c => insertByAnchor c acc) []).map Prod.snd

/-- Newest page first; each prepend reloads the window. An exception aborts the series. -/
def windowSeries (visible : List CardEvent) : List (List CardEvent) → Except String (List (List Rendered))
  | [] => .ok []
  | page :: rest => do
    let loaded := page ++ visible
    let cards ← windowCards loaded
    let later ← windowSeries loaded rest
    return cards :: later

end Unit35.Original
