import Lean.Data.Json

namespace HarnessSecurity.PiJSONNumber

private def fractionBits := 2^52
def infinityBits : Nat := 2047 * fractionBits

private def ratio (n : Nat) (base : Nat) (e : Int) : Nat × Nat :=
  if e < 0 then (n,base^e.natAbs) else (n*base^e.toNat,1)

/-- Positive binary64 bit pattern to its exact rational value. -/
def exactRatio (bits : Nat) : Nat × Nat :=
  let exponent := bits / fractionBits
  let fraction := bits % fractionBits
  if exponent = 0 then ratio fraction 2 (-1074)
  else ratio (fractionBits + fraction) 2 ((exponent : Int)-1075)

def exactNumber (bits : Nat) : Lean.JsonNumber :=
  let exponent := bits / fractionBits
  let fraction := bits % fractionBits
  let m := if exponent = 0 then fraction else fractionBits + fraction
  let e : Int := if exponent = 0 then -1074 else (exponent : Int)-1075
  if e < 0 then ⟨m*5^e.natAbs,e.natAbs⟩ else ⟨m*2^e.toNat,0⟩

private def roundEven (p q : Nat) : Nat :=
  let k := p/q
  let r := 2*(p%q)
  if r < q || (r == q && k%2 == 0) then k else k+1

private def floorLog (p q base : Nat) (estimate : Int) : Int :=
  let (u,v) := ratio 1 base estimate
  if p*v < q*u then estimate-1 else estimate

/-- Nearest binary64 magnitude, including ties to an even significand. -/
def nearestBits (p q : Nat) : Nat :=
  if p = 0 then 0 else
  let e := floorLog p q 2 ((p.log2 : Int) - q.log2)
  if e > 1023 then infinityBits else
  let (u,v) := ratio 1 2 (max (-1074) (e-52))
  (e+1022).toNat * fractionBits + roundEven (p*v) (q*u)

private def renderDecimal (digits : Nat) (scale : Int) : String := Id.run do
  let full := (toString digits).toList
  let position : Int := (full.length : Int) + scale
  let sig := (full.reverse.dropWhile (· == '0')).reverse
  let zeros := fun n => String.ofList (List.replicate n '0')
  if position > 0 && position ≤ 21 then
    if position.toNat ≥ sig.length then return String.ofList sig ++ zeros (position.toNat - sig.length)
    return String.ofList (sig.take position.toNat) ++ "." ++ String.ofList (sig.drop position.toNat)
  if -6 < position && position ≤ 0 then
    return "0." ++ zeros position.natAbs ++ String.ofList sig
  let exponent := position-1
  return String.ofList (sig.take 1) ++ (if sig.length > 1 then "." ++ String.ofList (sig.drop 1) else "") ++
    "e" ++ (if exponent ≥ 0 then "+" else "") ++ toString exponent

structure Decimal where
  digits : Nat
  scale : Int
  deriving DecidableEq, Repr

def Decimal.bits (d : Decimal) : Nat :=
  let (u,v) := ratio 1 10 d.scale
  nearestBits (d.digits*u) v

/-- The two adjacent base-10 grid points are tried nearest first. Powers of
    two have asymmetric rounding intervals. -/
private def grid (p q : Nat) (scale : Int) : List Decimal :=
  let (u,v) := ratio 1 10 scale
  let dividend := p*v
  let divisor := q*u
  let first := roundEven dividend divisor
  let second := if first = dividend/divisor then first+1 else first-1
  [⟨first,scale⟩,⟨second,scale⟩]

def searchOrder (bits : Nat) : List Decimal :=
  let (p,q) := exactRatio bits
  let e := floorLog p q 10 (((toString p).length : Int) - (toString q).length)
  (List.range 17).flatMap (fun (i : Nat) => grid p q (e-(i:Int)))

def selected (bits : Nat) := (searchOrder bits).find? (fun d => d.bits == bits)

theorem selected_iff (bits : Nat) (d : Decimal) :
    selected bits = some d ↔ d.bits = bits ∧ ∃ before after_,
      searchOrder bits = before ++ d :: after_ ∧ ∀ c ∈ before, c.bits ≠ bits := by
  simp [selected,List.find?_eq_some_iff_append]

def magnitude (bits : Nat) : String :=
  if bits = 0 then "0" else if bits ≥ infinityBits then "null" else
  match selected bits with
  | some d => renderDecimal d.digits d.scale
  | none =>
    let exact := exactNumber bits
    renderDecimal exact.mantissa.natAbs (-(exact.exponent : Int))

def number (n : Lean.JsonNumber) : String :=
  let bits := nearestBits n.mantissa.natAbs (10^n.exponent)
  if n.mantissa < 0 && bits != 0 && bits < infinityBits then "-" ++ magnitude bits else magnitude bits

theorem zero_spelling (exponent : Nat) : number ⟨0,exponent⟩ = "0" := by
  simp [number,nearestBits,magnitude]

end HarnessSecurity.PiJSONNumber
