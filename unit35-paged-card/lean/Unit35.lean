import Unit34
open Lean Unit31 Unit34
namespace Unit35

/-- Only finalized declarations in the loaded window and earlier than the result are eligible. -/
def belongsTo (r : Result) (c : Call) : Bool := key c == resultKey r && c.seq < r.seq

def row (r : Result) (c : Option Call) : Rendered :=
  ⟨⟨r.turn, (c.map Call.name).getD "", if r.payload.failed then "error" else "ok",
     r.payload.id, r.payload.values⟩, (c.map Call.arg).toList⟩

def project (decls : List Call) (r : Result) := row r (decls.find? (belongsTo r))

theorem result_only_has_no_head (r : Result) : project [] r = row r none := rfl

theorem prepend_unrelated (older loaded : List Call) (r : Result)
    (h : ∀ c ∈ older, belongsTo r c = false) :
    project (older ++ loaded) r = project loaded r := by
  induction older with
  | nil => rfl
  | cons c cs ih =>
    have no := h c (by simp)
    have rest : ∀ v ∈ cs, belongsTo r v = false := fun v hv => h v (by simp [hv])
    simpa [project, List.find?, no] using ih rest

theorem own_declaration_restores_head (c : Call) (r : Result)
    (same : key c = resultKey r) (earlier : c.seq < r.seq) :
    project [c] r = row r (some c) := by simp [project, belongsTo, same, earlier]

theorem same_id_wrong_step_cannot_supply_head (a : Call) (r : Result) (steps : a.step ≠ r.step)
    (loaded : List Call) : project (a :: loaded) r = project loaded r := by
  have diff : key a ≠ resultKey r := by
    intro h
    exact steps (congrArg (fun x => x.2.1) h)
  have no : belongsTo r a = false := by simp [belongsTo, beq_eq_false_iff_ne.mpr diff]
  simp [project, List.find?, no]

structure Window where
  declarations : List Call
  results : List Result
  cards : List Rendered
  deriving FromJson

structure Trace where
  tail : Window
  own : Option Window
  full : Window
  deriving FromJson

def judge (id : String) (o : Trace) : Option String := Id.run do
  let [a,b] := o.full.declarations | return some "missing declarations"
  let [r,s] := o.full.results | return some "missing results"
  if a.turn != b.turn || a.step >= b.step || a.id != id || b.id != id ||
      a.name != "unit35_first_probe" || b.name != "unit32_probe" ||
      a.arg != "ARG_ALPHA" || b.arg != "ARG_FRESH" || key a != resultKey r || key b != resultKey s ||
      !(a.seq < r.seq && r.seq < b.seq && b.seq < s.seq) then return some "wrong occurrences"
  if r.payload != ⟨id,false,["RESULT_ALPHA"]⟩ || s.payload != ⟨id,true,["notStarted"]⟩ ||
      !s.sources.isEmpty then return some "wrong outcomes"
  if !o.tail.declarations.isEmpty || o.tail.results != [s] then return some "opening window"
  if o.tail.cards != [project [] s] then return some "premature card head"
  if let some own := o.own then
    if own.declarations != [b] || own.results != [s] then return some "declaration window"
    if own.cards != [project [b] s] then return some "own declaration missing"
  if o.full.cards != [project [a,b] r, project [a,b] s] then return some "full history card mismatch"
  return none
end Unit35
