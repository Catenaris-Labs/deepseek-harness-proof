import Recovery

open DshRecovery

structure Fixture where
  name : String
  events : List Event
  expected : Lean.Json
  deriving Lean.FromJson

def main : IO Unit := do
  let input ← IO.getStdin
  let mut count := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let f : Fixture ← IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson?)
    let got := Lean.toJson (recover f.events)
    if got != f.expected then
      throw (IO.userError s!"{f.name}: expected {f.expected.compress}, got {got.compress}")
    count := count + 1
  if count == 0 then throw (IO.userError "Empty comparison")
  IO.println s!"Matched {count} production TypeScript executions."
