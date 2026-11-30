import Unit2.Model

namespace Unit2.Rules

structure Names where
  x : Option String
  y : Option String
  deriving Lean.FromJson, BEq, Inhabited

structure View where
  get : Names
  exec : Names
  defs : List String
  deriving Lean.FromJson

structure Frame where
  error : Option String
  G : View
  A : View
  B : View
  snapA : Option Names
  snapB : Option Names
  deriving Lean.FromJson

structure VisibilityFrames where
  steps : List Frame
  deriving Lean.FromJson

/-- Evidence for a successful operation, indexed by the disposer that owns it. -/
structure Registration where
  owner : Sc
  name : Nm
  label : String
  atStep : Nat
  deriving BEq

structure Filter where
  owner : Sc
  allow : Option AllowV
  deny : Option Nm
  atStep : Nat

structure Witnesses where
  regs : List Registration := []
  filters : List Filter := []
  snapshot : Option (List Registration) := none

private def layers (v : Variant) : Sc → List Sc
  | .G => [.G]
  | .A => [.A, .G]
  | .B => if v == .flat then [.B, .G] else [.B, .A, .G]

private def permits (filter : Filter) (name : Nm) : Bool :=
  filter.deny != some name && match filter.allow with
    | none => true
    | some .x => name == .x
    | some .y => name == .y
    | some .none_ => false

/-- V2 V3 V5 V7. Pick the nearest registration before applying inherited
restrictions. Under Q5 the owner's filter may exempt its own registration. -/
private def entitled (v : Variant) (w : Witnesses) (scope : Sc) (name : Nm) : Option Registration := do
  let ancestors := layers v scope
  let reg ← ancestors.findSome? fun sc => w.regs.find? fun r => r.owner == sc && r.name == name
  guard (scope == reg.owner || w.filters.all fun f =>
    !ancestors.contains f.owner || (v == .ownExempt && f.owner == reg.owner) || permits f name)
  return reg

private def viewNames (regs : List Registration) : Names :=
  let label := fun name => (regs.find? (·.name == name)).map (·.label)
  ⟨label .x, label .y⟩

private def admitted (v : Variant) (w : Witnesses) (scope : Sc) : List Registration :=
  [.x, .y].filterMap (entitled v w scope)

/-- V8. Order in definitions is immaterial, but identities and multiplicity matter. -/
private def agrees (actual : View) (regs : List Registration) : Bool :=
  let names := viewNames regs
  actual.get == names && actual.exec == names &&
    actual.defs.mergeSort == (regs.map (·.label)).mergeSort

private def labelFor (sc : Sc) (index : Nat) : String :=
  (match sc with | .G => "G" | .A => "A" | .B => "B") ++ toString index

private def register (w : Witnesses) (sc : Sc) (name : Nm) (i origin : Nat)
    (error : Option String) : Option Witnesses := do
  if w.regs.any (fun r => r.owner == sc && r.name == name) then
    guard (error == some "duplicate")  -- V1
    return w
  guard error.isNone
  return { w with regs := ⟨sc, name, labelFor sc origin, i⟩ :: w.regs }

/-- V1 V4 V6 V9. Validate each operation's *observed* receipt before using
it as a witness for later views. V4 does not prescribe priority among errors. -/
private def receipt (v : Variant) (history : List Op) (i : Nat) (w : Witnesses)
    (op : Op) (error : Option String) : Option Witnesses := do
  match op with
  | .reg sc n => register w sc n i i error
  | .rereg origin =>
    let some (.reg sc n) := history[origin]? | none
    register w sc n i origin error
  | .restrict sc allow deny =>
    let parents := (layers v sc).drop 1
    let unknown := fun n => !w.regs.any (fun r => parents.contains r.owner && r.name == n)
    let blocked := (allow == some .x && unknown .x) || (allow == some .y && unknown .y) ||
      deny.any unknown
    let errors := [(sc == .G, "global"), (allow.isNone && deny.isNone, "empty"), (blocked, "unknown")]
    let possible := (errors.filter (·.1)).map (·.2)
    if possible.isEmpty then
      guard error.isNone
      return { w with filters := ⟨sc,allow,deny,i⟩ :: w.filters }
    guard (error.any possible.contains)
    return w
  | .undo k =>
    guard error.isNone
    return { w with regs := w.regs.filter (·.atStep != k), filters := w.filters.filter (·.atStep != k) }
  | .snap =>
    guard error.isNone
    return { w with snapshot := some (admitted v w .B) }
  | .close =>
    guard error.isNone
    return { w with snapshot := w.snapshot.map (fun _ => []) }

private def frameMatches (v : Variant) (w : Witnesses) (f : Frame) : Bool :=
  let current := admitted v w .B
  agrees f.G (admitted v w .G) && agrees f.A (admitted v w .A) && agrees f.B current &&
    f.snapA == w.snapshot.map (fun _ => ⟨none, none⟩) &&
    f.snapB == w.snapshot.map (fun saved => viewNames (saved.filter current.contains))

def accepts (v : Variant) (i : VisibilityInput) (o : VisibilityFrames) : Bool := Id.run do
  if i.steps.length != o.steps.length then return false
  let mut w : Witnesses := {}
  for ((op, frame), ix) in (i.steps.zip o.steps).zipIdx do
    let some next := receipt v i.steps ix w op frame.error | return false
    if !frameMatches v next frame then return false
    w := next
  return true

end Unit2.Rules
