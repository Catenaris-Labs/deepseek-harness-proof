import Lean.Data.Json

/-! Independent judge for B1–B4 of `spec/isolation/unit44-ptc-budgets.md` on the
production output ledger. It reads the inputs and observed frames and does not use
the semantic model. The budget counts the JSON serialization of the output array. -/

open Lean

namespace Unit44.Rules

structure Input where
  cap : Nat
  entries : List String
  diagnostic : Option String
  deriving FromJson

structure Frame where
  entries : List String
  truncated : Bool
  deriving FromJson

structure Answer where
  value : List Frame
  deriving FromJson

/-- UTF-8 bytes of one character inside a JSON string. -/
def charBytes (c : Char) : Nat :=
  if c == '"' || c == '\\' || c == '\n' || c == '\r' || c == '\t' || c.toNat == 8 || c.toNat == 12 then 2
  else if c.toNat < 0x20 then 6
  else c.utf8Size

def stringBytes (s : String) : Nat := 2 + (s.toList.map charBytes).foldl (· + ·) 0

/-- Bytes of the serialized array `[e1,e2,…]`. -/
def arrayBytes (es : List String) : Nat :=
  2 + (es.map stringBytes).foldl (· + ·) 0 + (es.length - 1)

def isPrefix (a b : List String) : Bool := a.length ≤ b.length && b.take a.length == a

/-- B1: the retained entries are the inputs so far, except that the last retained one
may be a prefix of its input when output was truncated there. -/
def orderedPrefix (input retained : List String) : Bool :=
  match retained.reverse with
  | [] => true
  | last :: rest =>
      let k := rest.length
      isPrefix rest.reverse input && (input[k]?.map (fun t => last.isPrefixOf t)).getD false

def Spec (i : Input) (o : Answer) : Prop :=
  let frames := o.value
  (frames.length == i.entries.length + 1 &&
    (List.range i.entries.length).all (fun k =>
      match frames[k]? with
      | none => false
      | some f =>
        let seen := i.entries.take (k + 1)
        orderedPrefix seen f.entries &&
          -- B3: within the budget.
          arrayBytes f.entries ≤ i.cap &&
          -- B2: truncation is reported exactly when something was dropped, and it sticks.
          f.truncated == (f.entries != seen) &&
          (k == 0 || match frames[k - 1]? with
                     | some p => !p.truncated || f.entries == p.entries
                     | none => false)) &&
    (match frames.getLast?, frames[i.entries.length - 1]? with
     | some final, last =>
         let before := (last.map (·.entries)).getD []
         let beforeTrunc := (last.map (·.truncated)).getD false
         arrayBytes final.entries ≤ i.cap &&
         -- B4: finalization may only shorten the retained prefix, and only for a diagnostic.
         orderedPrefix before final.entries &&
         (i.diagnostic.isSome || final.entries == before) &&
         (!beforeTrunc || final.truncated) &&
         (final.entries == before || final.truncated)
     | none, _ => false)) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit44.Rules
