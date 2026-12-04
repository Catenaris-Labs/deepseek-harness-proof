namespace HarnessSecurity.PiObjectKeys

def index (key : String) : Option Nat := do
  let n ← key.toNat?
  guard (n < 4294967295 && key == toString n)
  return n

end HarnessSecurity.PiObjectKeys
