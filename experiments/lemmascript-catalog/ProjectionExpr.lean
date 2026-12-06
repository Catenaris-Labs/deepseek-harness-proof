namespace HarnessSecurity.Projection

def codeUnits : List Char → Nat
  | [] => 0
  | c :: cs => (if c.toNat > 65535 then 2 else 1) + codeUnits cs


def safeInteger (n : Int) : Bool := decide (-9007199254740991 ≤ n ∧ n ≤ 9007199254740991)

class Domain (α : Type) where
  accepts : α → Bool

instance : Domain Bool := ⟨fun _ => true⟩
instance : Domain Int := ⟨safeInteger⟩
instance : Domain String := ⟨fun s => safeInteger (codeUnits s.toList)⟩
instance [Domain α] : Domain (Array α) :=
  ⟨fun xs => decide (xs.size < 2^32) && xs.all Domain.accepts⟩

/-- Pure expressions in the typed, dense-array and integer projection fragment.
    Inputs and array predicate arguments are already evaluated values. -/
inductive Expr : Type → Type 1 where
  | value [Domain α] (a : α) : Expr α
  | bindValue (x : Expr α) (next : α → Expr β) : Expr β
  | choose (test : Expr Bool) (yes no : Expr α) : Expr α
  | neg (x : Expr Bool) : Expr Bool
  | both (x y : Expr Bool) : Expr Bool
  | either (x y : Expr Bool) : Expr Bool
  | eqv [BEq α] (x y : Expr α) : Expr Bool
  | add (x y : Expr Int) : Expr Int
  | sub (x y : Expr Int) : Expr Int
  | mul (x y : Expr Int) : Expr Int
  | rem (x y : Expr Int) : Expr Int
  | lt (x y : Expr Int) : Expr Bool
  | le (x y : Expr Int) : Expr Bool
  | cat (x y : Expr String) : Expr String
  | units (x : Expr String) : Expr Int
  | empty : Expr (Array α)
  | push (xs : Expr (Array α)) (x : Expr α) : Expr (Array α)
  | includes [BEq α] (xs : Expr (Array α)) (x : Expr α) : Expr Bool
  | any (xs : Expr (Array α)) (p : α → Expr Bool) : Expr Bool
  | every (xs : Expr (Array α)) (p : α → Expr Bool) : Expr Bool
  | filter (xs : Expr (Array α)) (p : α → Expr Bool) : Expr (Array α)

@[simp] theorem units_empty (s : String) : codeUnits s.toList = 0 ↔ s.length = 0 := by
  cases h : s.toList with
  | nil => simp [← String.length_toList, h, codeUnits]
  | cons c cs => simp [← String.length_toList, h, codeUnits]; split <;> omega

@[simp] theorem units_int_empty (s : String) : (codeUnits s.toList : Int) = 0 ↔ s = "" := by
  change Int.ofNat _ = Int.ofNat 0 ↔ _
  rw [Int.ofNat.injEq, units_empty]
  simp

def Expr.eval : {α : Type} → Expr α → α
  | _, @Expr.value _ _ a => a
  | _, .bindValue x next => (next x.eval).eval
  | _, .choose test yes no => bif test.eval then yes.eval else no.eval
  | _, .neg x => !x.eval
  | _, .both x y => x.eval && y.eval
  | _, .either x y => x.eval || y.eval
  | _, @Expr.eqv _ inst x y => @BEq.beq _ inst x.eval y.eval
  | _, .add x y => x.eval + y.eval
  | _, .sub x y => x.eval - y.eval
  | _, .mul x y => x.eval * y.eval
  | _, .rem x y => Int.tmod x.eval y.eval
  | _, .lt x y => decide (x.eval < y.eval)
  | _, .le x y => decide (x.eval ≤ y.eval)
  | _, .cat x y => x.eval ++ y.eval
  | _, .units x => Int.ofNat (codeUnits x.eval.toList)
  | _, .empty => #[]
  | _, .push xs x => xs.eval.push x.eval
  | _, @Expr.includes t inst xs x => @Array.contains t inst xs.eval x.eval
  | _, .any xs p => xs.eval.any fun a => (p a).eval
  | _, .every xs p => xs.eval.all fun a => (p a).eval
  | _, .filter xs p => xs.eval.filter fun a => (p a).eval


/-- Exact-integer side conditions along the evaluated path. Calls and constants
    evaluate their arguments and initializers even when the result is discarded. -/
def Expr.admissible : {α : Type} → Expr α → Bool
  | _, @Expr.value _ domain x => domain.accepts x
  | _, .bindValue x next => x.admissible && (next x.eval).admissible
  | _, .choose t yes no => t.admissible && (if t.eval then yes.admissible else no.admissible)
  | _, .neg x => x.admissible
  | _, .both x y => x.admissible && (!x.eval || y.admissible)
  | _, .either x y => x.admissible && (x.eval || y.admissible)
  | _, @Expr.eqv _ _ x y => x.admissible && y.admissible
  | _, .add x y => x.admissible && y.admissible && safeInteger (x.eval + y.eval)
  | _, .sub x y => x.admissible && y.admissible && safeInteger (x.eval - y.eval)
  | _, .mul x y => x.admissible && y.admissible && safeInteger (x.eval * y.eval)
  | _, .rem x y => x.admissible && y.admissible && y.eval != 0
  | _, .lt x y | _, .le x y => x.admissible && y.admissible
  | _, .cat x y => x.admissible && y.admissible && Domain.accepts (x.eval ++ y.eval)
  | _, .units x => x.admissible
  | _, .empty => true
  | _, .push xs x => xs.admissible && x.admissible && decide (xs.eval.size + 1 < 2^32)
  | _, @Expr.includes _ _ xs x => xs.admissible && x.admissible
  | _, .any xs p => xs.admissible && (xs.eval.anyM (m := Option) fun x =>
      if (p x).admissible then some (p x).eval else none).isSome
  | _, .every xs p => xs.admissible && (xs.eval.allM (m := Option) fun x =>
      if (p x).admissible then some (p x).eval else none).isSome
  | _, .filter xs p => xs.admissible && xs.eval.all fun x => (p x).admissible

def Expr.checked (e : Expr α) : Option α := if e.admissible then some e.eval else none

theorem checked_iff (e : Expr α) (v : α) :
    e.checked = some v ↔ e.admissible = true ∧ e.eval = v := by
  cases h : e.admissible <;> simp [Expr.checked,h]

theorem choose_cond (b : Bool) (x y : α) : (bif b then x else y) = (if b then x else y) := by
  cases b <;> rfl

macro "projection_eq" : tactic => `(tactic| first | rfl | (simp <;> grind [units_int_empty]))

macro "projection_cat_eq " unfoldDefs:tactic : tactic => `(tactic|
  first | (solve | $unfoldDefs; simp only [Expr.eval, choose_cond, beq_iff_eq, String.append_assoc])
        | projection_eq)

end HarnessSecurity.Projection
