import Lean.Data.Json

/-! Independent judges for P1 and P2 of `spec/ui/unit41-live-pagination.md` on the
production assembler. They read the plan and observed views and do not use the
semantic model. -/

open Lean

namespace Unit41.Rules

structure Page where
  first : Nat
  values : List String
  deriving FromJson

structure Input where
  opening : Page
  history : Page
  arrival : Page
  liveFirst : Bool
  deriving FromJson

def rows (p : Page) : List (Nat × String) := (List.range p.values.length).zip p.values |>.map fun (i, v) => (p.first + i, v)

/-- The loaded messages after each delivery, in sequence order and each once. -/
def loadedAfter (i : Input) (redelivery : Bool) : List (List (Nat × String)) :=
  let deliveries :=
    if i.liveFirst then [rows i.arrival, rows i.history] ++ (if redelivery then [rows i.history, rows i.history] else [])
    else [rows i.history] ++ (if redelivery then [rows i.history] else []) ++ [rows i.arrival] ++
      (if redelivery then [rows i.history] else [])
  let (_, views) := deliveries.foldl (fun (loaded, views) page =>
    let next := loaded ++ page.filter (fun r => !loaded.any (·.1 == r.1))
    (next, views ++ [next])) (rows i.opening, [rows i.opening])
  views.map fun v => (v.toArray.qsort (fun a b => a.1 < b.1)).toList

structure Texts where
  value : List (List String)
  deriving FromJson

def WindowsSpec (i : Input) (o : Texts) : Prop :=
  o.value = (loadedAfter i false).map (·.map (·.2))

instance (i : Input) (o : Texts) : Decidable (WindowsSpec i o) := by unfold WindowsSpec; infer_instance

structure Messages where
  value : List (List (String × String))
  deriving FromJson

def RedeliverySpec (i : Input) (o : Messages) : Prop :=
  o.value = (loadedAfter i true).map (·.map fun (seq, text) => (s!"message-{seq}", text))

instance (i : Input) (o : Messages) : Decidable (RedeliverySpec i o) := by unfold RedeliverySpec; infer_instance

end Unit41.Rules
