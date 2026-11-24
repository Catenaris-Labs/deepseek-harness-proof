import Model
import Lean.Data.Json

/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Unit41

def prepend (history current : List α) := history ++ current

def appendLive (current live : List α) := current ++ live

/-- A page is contiguous with one edge of the visible window. Sequence
    coordinates distinguish equal messages at different positions. -/
structure SequenceWindow (α : Type) where
  first : Nat
  items : List α
  deriving DecidableEq

def olderPage (w : SequenceWindow α) (first : Nat) (xs : List α) : SequenceWindow α :=
  if first + xs.length = w.first then ⟨first, xs ++ w.items⟩ else w

def livePage (w : SequenceWindow α) (first : Nat) (xs : List α) : SequenceWindow α :=
  if first = w.first + w.items.length then {w with items := w.items ++ xs} else w

/-- The producer is specified by its turn count, before either the follow
    connection or the page RPC exists. Pagination may cut the history anywhere. -/
def producerMessages (turns : Nat) : List String :=
  (List.range turns).flatMap fun i =>
    let n := i + 1
    let label := (if n < 10 then "0" else "") ++ toString n
    ["U41_Q" ++ label, "U41_A" ++ label]

structure PaginationTrace where
  older : List String
  tail : List String
  live : List String
  screen : List String
  disk : List String
  deriving FromJson

def judge (mode : String) (t : PaginationTrace) : Option String := Id.run do
  if !["page-first","live-first"].contains mode then return some "mode"
  if t.older.isEmpty || t.tail.isEmpty || t.live.isEmpty then return some "missing interval"
  let history := producerMessages 28
  let delta := (producerMessages 29).drop history.length
  if t.older ++ t.tail != history || t.live != delta then return some "producer input"
  let tail : SequenceWindow String := ⟨t.older.length, t.tail⟩
  let cursor := tail.first + t.tail.length
  let view := if mode == "live-first" then olderPage (livePage tail cursor t.live) 0 t.older
              else livePage (olderPage tail 0 t.older) cursor t.live
  let expected := view.items
  if t.disk != expected then return some "journal"
  if t.screen != expected then return some "display"
  return none

structure Page where
  first : Nat
  values : List String
  deriving FromJson

structure Script where
  opening : Page
  history : Page
  arrival : Page
  liveFirst : Bool
  deriving FromJson

def windows (s : Script) : List (List String) :=
  let w : SequenceWindow String := ⟨s.opening.first,s.opening.values⟩
  let older := fun v => olderPage v s.history.first s.history.values
  let live := fun v => livePage v s.arrival.first s.arrival.values
  if s.liveFirst then [w.items,(live w).items,(older (live w)).items]
  else [w.items,(older w).items,(live (older w)).items]

/-- Retain identities as well as text when a transport re-delivers an old page. -/
def deliveryTrace (s : Script) : List (List (String × String)) := Id.run do
  let rows := fun (p : Page) => p.values.zipIdx.map fun (text, offset) =>
    ("message-" ++ toString (p.first + offset), text)
  let w : SequenceWindow (String × String) := ⟨s.opening.first, rows s.opening⟩
  let history := fun v => olderPage v s.history.first (rows s.history)
  let live := fun v => livePage v s.arrival.first (rows s.arrival)
  let first := if s.liveFirst then live w else history w
  let second := history first
  let third := if s.liveFirst then history second else live second
  return [w.items, first.items, second.items, third.items, (history third).items]

structure WebPages where
  turns : Nat
  olderCount : Nat
  liveFirst : Bool
  deriving FromJson

def webPages (i : WebPages) : List (List String) :=
  let past := producerMessages i.turns
  let next := producerMessages (i.turns + 1)
  let s : Script := ⟨⟨i.olderCount, past.drop i.olderCount⟩, ⟨0, past.take i.olderCount⟩,
    ⟨past.length, next.drop past.length⟩, i.liveFirst⟩
  windows s ++ [next]

def pageStep (w : SequenceWindow α) (e : Model.PageEdge × Nat × List α) :=
  match e.1 with | .older => olderPage w e.2.1 e.2.2 | .live => livePage w e.2.1 e.2.2

def nativeInput (k : Model.CardOccurrence) : Model.SessionOp → Option (Model.PageEdge × Nat × List Model.LoggedCall)
  | .signal j (.page edge first rows) => if k = j then some ((edge,first,rows)) else none
  | _ => none

end Unit41
