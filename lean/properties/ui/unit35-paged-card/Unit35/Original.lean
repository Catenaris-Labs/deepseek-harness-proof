import Unit35.Model

/-! The original `2e39e70` conversation assembler and tool card over a paged window, as the
model of the code under test: `Unit31.OriginalChat` (written from the original sources) with
this unit's events. `windowSeries` in `Model.lean` is the fork `254a15c`, the `fixed`
variant. -/

open Lean Unit31 Unit34
open Model (LoggedCall LoggedResult)

namespace Unit35.Original

def toChat : CardEvent → OriginalChat.ChatEvent
  | .declare c => .declare c
  | .start c => .start c
  | .finish r _ => .finish r

/-- The cards of one loaded window (events in seq order), ordered by anchor. -/
def windowCards (events : List CardEvent) : Except String (List Rendered) :=
  (OriginalChat.windowCards (events.map toChat)).map (·.map fun (c, args) => { toCard := c, args })

/-- Newest page first; each prepend reloads the window. An exception aborts the series. -/
def windowSeries (visible : List CardEvent) : List (List CardEvent) → Except String (List (List Rendered))
  | [] => .ok []
  | page :: rest => do
    let loaded := page ++ visible
    let cards ← windowCards loaded
    let later ← windowSeries loaded rest
    return cards :: later

/-- The original's cards at each paging stage of `pagePlan`. -/
def browserPages (i : PageScript) : Except String (List (List Rendered)) := do
  let loaded ← windowSeries [] (pagePlan i).1
  let reloaded ← windowSeries [] (pagePlan i).2
  return loaded ++ reloaded

end Unit35.Original
