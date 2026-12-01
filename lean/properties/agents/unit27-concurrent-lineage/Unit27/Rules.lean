import Lean.Data.Json

/-! Independent judge for P1–P5 of `spec/agents/unit27-concurrent-lineage.md` on the Web
observation of `evidence/agents/unit27-concurrent-lineage/concurrent-lineage.e2e.ts`. It
reads the composition mode and the observation and does not use the semantic model.

Fixture facts: both Sessions issue the root call `unit27-shared`; the levels of each mode
are fixed by the program bindings the fixture registers; A enters first, B is released
first. Sessions are reported as `A` and `B`. -/

open Lean

namespace Unit27.Rules

structure Input where
  mode : String
  deriving FromJson

structure Link where
  name : String
  callId : String
  parent : Option String
  root : String
  deriving FromJson, BEq

structure Finish where
  name : String
  callId : String
  parent : Option String
  root : String
  payload : String
  isError : Bool
  deriving FromJson

structure Lane where
  starts : List Link
  finishes : List (Option Finish)
  deriving FromJson

structure Checkpoint where
  lanes : List Lane
  entered : List (Option String)
  completed : List (Option String)
  deriving FromJson

structure Guard where
  name : String
  callId : String
  root : String
  agent : Bool
  toolSet : Bool
  parent : Bool
  deriving FromJson

structure Output where
  callId : String
  payload : String
  deriving FromJson

structure Body where
  session : Option String
  callId : String
  payload : String
  deriving FromJson

structure Reply where
  callId : String
  payload : String
  isError : Bool
  deriving FromJson

structure Final where
  session : Option String
  agent : Nat
  toolSet : Nat
  starts : List Link
  finishes : List (Option Finish)
  outputs : List Output
  guards : List Guard
  body : Option Body
  model : Option Reply
  foreignShown : Nat
  deriving FromJson

structure Paths where
  A : List (List String)
  B : List (List String)
  deriving FromJson

structure Held where
  alphaReplied : Bool
  alphaBody : Bool
  deriving FromJson

structure Answer where
  paths : Paths
  checkpoints : List Checkpoint
  whileHeld : Held
  a : Final
  b : Final
  distinctTokens : Bool
  deriving FromJson

def root := "unit27-shared"

/-- The levels each mode's fixture binds, outermost first. -/
def names (mode : String) : List String :=
  match mode with
  | "native" => ["probe_leaf"]
  | "standardPtc" => ["run_code", "probe_leaf"]
  | "composed" => ["run_code", "outer_program", "inner_program", "probe_leaf"]
  | _ => ["run_code", "outer_program", "middle_program", "inner_program", "probe_leaf"]

/-- `<parent>:ptc:<n>` with a positive decimal ordinal. -/
def childOf (parent child : String) : Bool :=
  match (child.drop (parent.length + 5)).toNat? with
  | some n => child.startsWith (parent ++ ":ptc:") && n > 0
  | none => false

/-- P2: the root owns itself; every later start names its direct parent and the root. -/
def chainOk : Option String → List Link → Bool
  | none, l :: rest => l.parent.isNone && l.callId == root && l.root == root && chainOk (some l.callId) rest
  | some p, l :: rest => l.parent == some p && childOf p l.callId && l.root == root && chainOk (some l.callId) rest
  | _, [] => true

def startsOk (mode : String) (starts : List Link) : Bool :=
  starts.map (·.name) == names mode && chainOk none starts

/-- P1 P4: results settle leaf first, each the same link as its start, with this Session's marker. -/
def finishesOk (starts : List Link) (label : String) (finishes : List (Option Finish)) : Bool :=
  finishes.length == starts.length &&
    (List.zip starts.reverse finishes).all fun (s, f) => match f with
      | some f => f.name == s.name && f.callId == s.callId && f.parent == s.parent && f.root == s.root &&
          f.payload == s!"RESULT_{label}" && !f.isError
      | none => false

def laneOk (mode label : String) (finished : Bool) (l : Lane) : Bool :=
  startsOk mode l.starts && (if finished then finishesOk l.starts label l.finishes else l.finishes.isEmpty)

/-- P5: A enters, then B; B completes while A is held, then A. -/
def checkpointsOk (mode : String) (cs : List Checkpoint) : Bool :=
  let some' := fun (xs : List String) => xs.map some
  match cs with
  | [c1, c2, c3, c4] =>
      (match c1.lanes with | [a] => laneOk mode "ALPHA" false a | _ => false) &&
      c1.entered == some' ["A"] && c1.completed.isEmpty &&
      (match c2.lanes with | [a, b] => laneOk mode "ALPHA" false a && laneOk mode "BRAVO" false b | _ => false) &&
      c2.entered == some' ["A", "B"] && c2.completed.isEmpty &&
      (match c3.lanes with | [a, b] => laneOk mode "ALPHA" false a && laneOk mode "BRAVO" true b | _ => false) &&
      c3.entered == some' ["A", "B"] && c3.completed == some' ["B"] &&
      (match c4.lanes with | [a, b] => laneOk mode "ALPHA" true a && laneOk mode "BRAVO" true b | _ => false) &&
      c4.entered == some' ["A", "B"] && c4.completed == some' ["B", "A"]
  | _ => false

/-- P1 P3 for one Session's final state. -/
def finalOk (mode session label : String) (l : Final) : Bool :=
  let payload := s!"RESULT_{label}"
  let leaf := (l.starts.getLast?.map (·.callId)).getD ""
  l.session == some session && l.agent > 0 && l.toolSet > 0 &&
    startsOk mode l.starts && finishesOk l.starts label l.finishes &&
    (match l.outputs with | [o] => o.callId == root && o.payload == payload | _ => false) &&
    l.guards.length == l.starts.length &&
    (List.zip l.guards l.starts).all (fun (g, s) =>
      g.name == s.name && g.callId == s.callId && g.root == s.root && g.agent && g.toolSet && g.parent) &&
    (match l.body with | some b => b.session == some session && b.callId == leaf && b.payload == payload | none => false) &&
    (match l.model with | some r => r.callId == root && r.payload == payload && !r.isError | none => false) &&
    l.foreignShown == 0

def pathOk (l : Final) (p : List (List String)) : Bool :=
  p == l.starts.map fun s => [s.callId, s.name, s.root]

def Spec (i : Input) (o : Answer) : Prop :=
  (finalOk i.mode "A" "ALPHA" o.a && finalOk i.mode "B" "BRAVO" o.b &&
    o.a.agent != o.b.agent && o.a.toolSet != o.b.toolSet && o.distinctTokens &&
    pathOk o.a o.paths.A && pathOk o.b o.paths.B &&
    checkpointsOk i.mode o.checkpoints && !o.whileHeld.alphaReplied && !o.whileHeld.alphaBody) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit27.Rules
