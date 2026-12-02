import Unit31.Model

/-! The original `2e39e70` Chat assembler and tool card: how the Web shows tool cards for a
loaded window of session events. Units 33–36 use it as the model of the code under test;
their `fixed` variants model the fork `254a15c`.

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

open Lean
open Model (LoggedCall LoggedResult)

namespace Unit31.OriginalChat

/-- A loaded session event the Chat view can see. -/
inductive ChatEvent | declare (c : LoggedCall) | start (c : LoggedCall) | finish (r : LoggedResult)

/-- The call ID a tool Context matches on, for the events that reach one. -/
def matchId : ChatEvent → Option Model.ToolCallId
  | .start c => some c.id
  | .finish r => some r.payload.id
  | .declare _ => none

def seq : ChatEvent → Nat
  | .start c => c.seq
  | .finish r => r.seq
  | .declare c => c.seq

/-- The card a result renders with an optional head, at turn `turn`, and the head's argument. -/
def render (turn : Nat) (head : Option LoggedCall) (r : LoggedResult) : Card × List String :=
  (⟨⟨turn, r.payload.id, if r.payload.failed then "error" else "ok", r.payload.values⟩,
    (head.map LoggedCall.name).getD ""⟩, (head.map LoggedCall.arg).toList)

/-- The tool root after a match: `none`, a running head, or a result with the head it took. -/
inductive Root | none | running (head : LoggedCall) | result (head : Option LoggedCall) (r : LoggedResult)

def apply : Root → ChatEvent → Root
  | _, .start c => .running c
  | .running h, .finish r => .result (some h) r
  | _, .finish r => .result none r
  | root, .declare _ => root

/-- One Context's card (with its anchor seq), from its matches in seq order. -/
def contextCard (ms : List ChatEvent) : Except String (Option (Nat × (Card × List String))) :=
  match ms with
  | [] => .ok none
  | (.start first) :: rest =>
    match rest.foldl apply (.running first) with
    | .result head r => .ok (some (first.seq, render first.turn head r))
    | _ => .ok none
  | m :: rest =>
    let finishes := (m :: rest).filterMap fun | .finish r => some r | _ => none
    if (m :: rest).any (fun | .start _ => true | _ => false) then
      .error "Error"
    else match finishes with
      | r :: _ => .ok (some (r.seq, render r.turn none r))
      | [] => .ok none

/-- Insert by anchor, after equal anchors (a stable insertion sort, structural so the kernel can run it). -/
def insertByAnchor {α : Type} (c : Nat × α) : List (Nat × α) → List (Nat × α)
  | [] => [c]
  | d :: ds => if c.1 < d.1 then c :: d :: ds else d :: insertByAnchor c ds

/-- The cards of one loaded window (events in seq order), ordered by anchor. -/
def windowCards (events : List ChatEvent) : Except String (List (Card × List String)) := do
  let ids := (events.filterMap matchId).eraseDups
  let mut cards : List (Nat × (Card × List String)) := []
  for id in ids do
    match ← contextCard (events.filter (matchId · == some id)) with
    | some c => cards := cards ++ [c]
    | none => pure ()
  return (cards.foldl (fun acc c => insertByAnchor c acc) []).map Prod.snd

/-- A whole session log in seq order: declarations, starts and results. -/
def logEvents (decls starts : List LoggedCall) (results : List LoggedResult) : List ChatEvent :=
  let events := decls.map ChatEvent.declare ++ starts.map ChatEvent.start ++ results.map ChatEvent.finish
  (events.foldl (fun acc e => insertByAnchor (seq e, e) acc) []).map Prod.snd

/-- The cards the original shows for a whole loaded log. None of the scripted logs throws;
a log that did would show no card. -/
def logCards (decls starts : List LoggedCall) (results : List LoggedResult) : List (Card × List String) :=
  match windowCards (logEvents decls starts results) with
  | .ok cards => cards
  | .error _ => []

end Unit31.OriginalChat
