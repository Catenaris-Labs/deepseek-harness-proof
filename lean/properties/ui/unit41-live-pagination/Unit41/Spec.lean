import Unit41.Proofs

/-! The rules of `spec/ui/unit41-live-pagination.md` as theorems about the model.

`olderPage` prepends a history page to a window and `livePage` appends live messages; both
place items by their log sequence. The original `2e39e70` and the fork `254a15c` agree on
this unit: its comparison shows no difference and no judge rejection on either. -/

open Lean

namespace Unit41.Spec

/-- P1: whichever arrives first, a history page and live messages give the same window. -/
theorem p1_commute (w : SequenceWindow α) (p : Nat) (old live : List α)
    (adjacent : p + old.length = w.first) :
    let cursor := w.first + w.items.length
    livePage (olderPage w p old) cursor live = olderPage (livePage w cursor live) p old :=
  indexed_page_and_live_commute (w := w) (p := p) (old := old) (live := live) (adjacent := adjacent)

theorem p1_order (older tail live : List α) :
    appendLive (prepend older tail) live = prepend older (appendLive tail live) :=
  page_live_commute (older := older) (tail := tail) (live := live)

theorem p1_windows (base history newPage : Page)
    (adjacent : history.first + history.values.length = base.first) :
    (windows ⟨base,history,newPage,true⟩).getLast? =
    (windows ⟨base,history,newPage,false⟩).getLast? :=
  windows_end_at_same_messages (base := base) (history := history) (newPage := newPage) (adjacent := adjacent)


/-- P2: a page delivered twice adds nothing; splitting history keeps every message once. -/
theorem p2_reread (w : SequenceWindow α) (p : Nat) (old : List α)
    (adjacent : p + old.length = w.first) (nonempty : old ≠ []) :
    olderPage (olderPage w p old) p old = olderPage w p old :=
  rereading_page_is_inert (w := w) (p := p) (old := old) (adjacent := adjacent) (nonempty := nonempty)

theorem p2_split (turns cut : Nat) :
    (producerMessages turns).take cut ++ (producerMessages turns).drop cut = producerMessages turns :=
  splitting_history_preserves_produced_messages (turns := turns) (cut := cut)

theorem p2_length (older tail live : List α) :
    (appendLive (prepend older tail) live).length = older.length + tail.length + live.length :=
  page_live_length (older := older) (tail := tail) (live := live)


end Unit41.Spec
