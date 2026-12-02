import Proofs

namespace HarnessSecurity.WebSearch
open Pure

inductive Result (α : Type) where
  | page (rows : List α) (hasMore : Bool)
  | internalError
  deriving DecidableEq, Repr

/-- Starting after query validation with successful metadata enumeration and
no cancellation. Each entry is the optional cwd of one enumerated header.
The thunk stands for all remaining full-text work and its response. -/
def search (openAt : String) (cwds : List (Option String)) (fullText : Unit → Result α) :
    Bool × Result α :=
  if cwds.any Option.isSome then
    if sqliteSearchEnabled openAt then (true,fullText ()) else (false,.internalError)
  else (false,.page [] false)

theorem stock_outcomes (cwds : List (Option String)) (provider : Unit → Result α) :
    search webSearchOpenAt cwds provider =
      (false, if cwds.any Option.isSome then .internalError else .page [] false) := by
  cases h : cwds.any Option.isSome <;> simp [search,h,webSearchOpenAt,sqliteSearchEnabled]

theorem stock_content_independent (left right : List (Option String)) (p q : Unit → Result α)
    (samePresence : left.any Option.isSome = right.any Option.isSome) :
    search webSearchOpenAt left p = search webSearchOpenAt right q := by
  rw [stock_outcomes,stock_outcomes,samePresence]

theorem success_iff_no_searchable_header (cwds : List (Option String)) (p : Unit → Result α) :
    (search webSearchOpenAt cwds p).2 = .page [] false ↔ ∀ x ∈ cwds, x = none := by
  rw [stock_outcomes]
  cases h : cwds.any Option.isSome <;> simp_all [List.any_eq_true,Option.isSome_iff_ne_none]
  exact h

end HarnessSecurity.WebSearch
