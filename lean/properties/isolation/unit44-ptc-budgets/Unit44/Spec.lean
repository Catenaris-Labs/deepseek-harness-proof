import Unit44.Proofs

/-! The rules of `spec/isolation/unit44-ptc-budgets.md` as theorems about the model.

`fitPrefix` keeps the ordered output prefix within a budget, `retained` the kept bytes,
`offerText` and `advance` the sealed ledger and program after truncation or the deadline.
The original `2e39e70` and the fork `254a15c` agree on
this unit: its comparison shows no difference and no judge rejection on either. -/

open Lean

namespace Unit44.Spec

/-- B1: the kept output is an ordered prefix. -/
theorem b1_prefix (weight : α → Nat) (xs : List α) (budget : Nat) :
    (fitPrefix weight budget xs).IsPrefix xs :=
  retained_in_original_order (weight := weight) (xs := xs) (budget := budget)


/-- B2: once truncated, further output is dropped. -/
theorem b2_sealed (s : TextLedger) (entries : List String)
    (closed : s.truncated = true) : entries.foldl offerText s = s :=
  sealed_ledger_ignores_further_prints (s := s) (entries := entries) (closed := closed)


/-- B3, B4: kept output never exceeds the budget; short output is kept whole. -/
theorem b3_cost (weight : α → Nat) (xs : List α) (budget : Nat) :
    ((fitPrefix weight budget xs).map weight).sum ≤ budget :=
  prefix_cost_bounded (weight := weight) (xs := xs) (budget := budget)

theorem b3_bounded (n limit : Nat) : retained n limit ≤ limit :=
  bounded (n := n) (limit := limit)

theorem b3_short (n limit : Nat) (h : n ≤ limit) : retained n limit = n :=
  short_preserved (n := n) (limit := limit) (h := h)

theorem b4_overflow (n limit : Nat) (h : limit < n) : retained n limit < n :=
  overflows (n := n) (limit := limit) (h := h)


/-- B5: after the deadline no callback runs and no output is taken. -/
theorem b5_deadline (s : Program) (events : List RunEvent) (closed : s.timedOut) :
    events.foldl advance s = s :=
  deadline_seals_callbacks_and_text (s := s) (events := events) (closed := closed)


end Unit44.Spec
