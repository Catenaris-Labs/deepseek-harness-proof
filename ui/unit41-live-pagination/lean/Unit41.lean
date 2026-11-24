import Model
import Lean.Data.Json
open Lean
namespace Unit41

def prepend (history current : List α) := history ++ current
def appendLive (current live : List α) := current ++ live

theorem page_live_commute (older tail live : List α) :
    appendLive (prepend older tail) live = prepend older (appendLive tail live) := by
  simp [appendLive,prepend,List.append_assoc]
theorem page_live_length (older tail live : List α) :
    (appendLive (prepend older tail) live).length = older.length + tail.length + live.length := by
  simp [prepend,appendLive,Nat.add_assoc]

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

theorem indexed_page_and_live_commute (w : SequenceWindow α) (p : Nat) (old live : List α)
    (adjacent : p + old.length = w.first) :
    let cursor := w.first + w.items.length
    livePage (olderPage w p old) cursor live = olderPage (livePage w cursor live) p old := by
  simp [olderPage, livePage, adjacent, List.length_append, ← Nat.add_assoc, List.append_assoc]

theorem rereading_page_is_inert (w : SequenceWindow α) (p : Nat) (old : List α)
    (adjacent : p + old.length = w.first) (nonempty : old ≠ []) :
    olderPage (olderPage w p old) p old = olderPage w p old := by
  have positive := List.length_pos_iff.mpr nonempty
  have shifted : w.first ≠ p := by omega
  simp [olderPage, adjacent, shifted]

/-- The producer is specified by its turn count, before either the follow
    connection or the page RPC exists. Pagination may cut the history anywhere. -/
def producerMessages (turns : Nat) : List String :=
  (List.range turns).flatMap fun i =>
    let n := i + 1
    let label := (if n < 10 then "0" else "") ++ toString n
    ["U41_Q" ++ label, "U41_A" ++ label]

theorem splitting_history_preserves_produced_messages (turns cut : Nat) :
    (producerMessages turns).take cut ++ (producerMessages turns).drop cut = producerMessages turns :=
  List.take_append_drop ..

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

theorem windows_end_at_same_messages (base history newPage : Page)
    (adjacent : history.first + history.values.length = base.first) :
    (windows ⟨base,history,newPage,true⟩).getLast? =
    (windows ⟨base,history,newPage,false⟩).getLast? := by
  simp only [windows, ↓reduceIte, List.getLast?_cons_cons, List.getLast?_singleton]
  unfold olderPage livePage
  simp [adjacent, List.length_append, ← Nat.add_assoc]
  split <;> simp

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

/-- Only a contiguous live page extends a loaded window. -/
def sharedRefinement (w : SequenceWindow α) (first : Nat) : Smh.FnRefinement
    (Model.contiguousPage w.first first w.items) (fun xs => (livePage w first xs).items) where
  input := id
  output := id
  agrees := by
    intro x
    by_cases h : first = w.first + w.items.length <;> simp [livePage, Model.contiguousPage, h]

def pageStep (w : SequenceWindow α) (e : Model.PageEdge × Nat × List α) :=
  match e.1 with | .older => olderPage w e.2.1 e.2.2 | .live => livePage w e.2.1 e.2.2

def boundsRefinement (w : SequenceWindow α) : Smh.Refinement
    (⟨w,pageStep⟩ : Smh.Machine (SequenceWindow α) _) (Model.windowBounds (w.first,w.first + w.items.length)) where
  state v := (v.first,v.first + v.items.length)
  event e := some ⟨e.1,e.2.1,e.2.2.length⟩
  init := rfl
  step s e := by
    obtain ⟨edge,first,xs⟩ := e
    cases edge
    · by_cases h : first + xs.length = s.first <;>
        simp [pageStep, olderPage, Model.windowBounds, h, List.length_append, ← Nat.add_assoc]
    · by_cases h : first = s.first + s.items.length <;>
        simp [pageStep, livePage, Model.windowBounds, h, List.length_append, Nat.add_assoc]

def sessionTrace (k : Model.CardOccurrence) (w : SequenceWindow Model.LoggedCall) : Smh.Refinement Model.observedSession
    (Model.windowBounds (w.first,w.first + w.items.length)) :=
  Model.observeUnit (boundsRefinement w) (Model.onSurface k fun
    | .page edge first rows => some (edge,first,rows)
    | _ => none)

def liveRowCursor (k : Model.CardOccurrence) (owner : Model.SessionId) : Smh.Refinement Model.observedSession
    (Model.journalCursor owner) :=
  Model.observeSession _ (Model.onSurface k fun
    | .durableRow sid seq _ => some (.row sid seq)
    | .openJournal sid n => if sid = owner then some (.openAt n) else none
    | _ => none)

def sessionBounds (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol {} (fun e : Model.PageEdge × Nat × List Model.LoggedCall => .signal k (.page e.1 e.2.1 e.2.2)))
    (Model.windowBounds (0,0)) where
  state s := (s.surfaces k).pages
  event := fun e => some ⟨e.1,e.2.1,e.2.2.length⟩
  init := rfl
  step s e := by
    simp [Model.sessionProtocol,Model.sessionStep,Model.surfaceStep,Model.putAt]

theorem sessionBoundsMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks ((sessionBounds k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

def sessionBoundsExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine (Model.windowBounds (0,0)) :=
  Model.pageBoundsChannel.project k

theorem boundsRefinementInHost (w : SequenceWindow α) :
    Model.HostSubstitution (boundsRefinement w) :=
  Model.substituteInHost _

theorem sessionBoundsInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionBoundsExecution k)) :=
  Model.replayInHost _

def nativeInput (k : Model.CardOccurrence) : Model.SessionOp → Option (Model.PageEdge × Nat × List Model.LoggedCall)
  | .signal j (.page edge first rows) => if k = j then some ((edge,first,rows)) else none
  | _ => none

theorem boundsRefinementNative (k : Model.CardOccurrence) :
    Model.NativeAgreement (boundsRefinement (⟨0,[]⟩ : SequenceWindow Model.LoggedCall)) (sessionBoundsExecution k) (nativeInput k) := by
  apply Model.nativeAgreement
  intro e
  cases e <;> try rfl
  case signal j op =>
    by_cases same : k = j <;> cases op <;>
      simp [nativeInput,boundsRefinement,sessionBoundsExecution,Model.SurfaceChannel.project,
        Model.pageBoundsChannel,same]
  case stop j => by_cases same : k = j <;> simp [nativeInput,sessionBoundsExecution,Model.SurfaceChannel.project,
      Model.pageBoundsChannel,same]

end Unit41
