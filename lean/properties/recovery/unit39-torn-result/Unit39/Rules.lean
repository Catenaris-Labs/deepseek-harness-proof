import Lean.Data.Json

/-! Independent judges for T1–T3 of `spec/recovery/unit39-torn-result.md` on the JSONL
line scanner. They read the raw inputs and observations and do not use the semantic
model. -/

open Lean

namespace Unit39.Rules

/-! ### Framing: a prefix of three valid lines fed in chunks -/

structure FramingInput where
  ops : List (List Nat)
  deriving FromJson

structure Framing where
  seen : Nat
  committed : Nat
  records : Nat
  deriving FromJson

/-- T1: the committed prefix ends at the last newline; only complete lines are records. -/
def FramingSpec (i : FramingInput) (o : Framing) : Prop :=
  let bytes := i.ops.foldl (· ++ ·) []
  let committed := match (bytes.reverse.findIdx? (· == 10)) with
    | some k => bytes.length - k
    | none => 0
  (o.seen == bytes.length && o.committed == committed &&
    o.records == (bytes.filter (· == 10)).length) = true

instance (i : FramingInput) (o : Framing) : Decidable (FramingSpec i o) := by unfold FramingSpec; infer_instance

/-! ### Physical lines: valid rows, an unparsable complete line, or an unfinished one -/

structure PhysicalInput where
  strict : Bool
  lines : List String
  deriving FromJson

structure PhysicalAnswer where
  value : List (Bool × Nat)
  deriving FromJson

/-- T1: an unfinished final line is not a record. T2: strict mode rejects the first
unparsable complete line and stops. T3: recoverable mode admits nothing after it and may
reject later. With `strictReading` (Q39a), every unparsable complete line is rejected
when read, in either mode. -/
def physicalRun (strictReading strict : Bool) (count : Nat) (damaged : Bool) :
    List String → List (Bool × Nat) → Bool
  | [], [] => true
  | line :: lines, (threw, n) :: rest =>
      if threw then
        -- Rejection ends the read; it is allowed only for (or after) a damaged line.
        n == count && rest.isEmpty && (damaged || line == "malformed") &&
          (line == "malformed" || !strict) && (line == "malformed" || !strictReading)
      else if line == "malformed" then
        !(strict || strictReading) && n == count && physicalRun strictReading strict count true lines rest
      else if line == "eofFragment" || damaged then
        n == count && physicalRun strictReading strict count damaged lines rest
      else n == count + 1 && physicalRun strictReading strict (count + 1) damaged lines rest
  | _, _ => false

def PhysicalSpec (strictReading : Bool) (i : PhysicalInput) (o : PhysicalAnswer) : Prop :=
  physicalRun strictReading i.strict 0 false i.lines o.value = true

instance (r : Bool) (i : PhysicalInput) (o : PhysicalAnswer) : Decidable (PhysicalSpec r i o) := by
  unfold PhysicalSpec; infer_instance

end Unit39.Rules
