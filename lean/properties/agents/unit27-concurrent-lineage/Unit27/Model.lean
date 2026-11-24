import Model
import Lean.Data.Json


/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Unit27

structure Delivery where
  session : Model.SessionId
  callId : Model.ToolCallId
  payload : String
  deriving FromJson, DecidableEq

def inbox (sid : Model.SessionId) (events : List Delivery) : List Delivery :=
  events.filter (fun e => decide (e.session = sid))

structure Node where
  name : Model.ToolName
  callId : Model.ToolCallId
  parent : Option Model.ToolCallId
  root : Model.ToolCallId
  deriving FromJson, DecidableEq, ToJson

def descend (p : Node) (ordinal : Nat) (name : String) : Node :=
  ⟨name, Model.childId p.callId ordinal, some p.callId, p.root⟩

def chain (p : Node) : List (Nat × String) → List Node
  | [] => []
  | (n,name) :: rest => let c := descend p n name; c :: chain c rest

def linked (p : Node) : List Node → Prop
  | [] => True
  | c :: rest => c.parent = some p.callId ∧ c.root = p.root ∧ linked c rest

inductive CompositionMode | native | standardPtc | composed | deeper deriving FromJson

def rootId := "unit27-shared"

def tree (m : CompositionMode) : List Node :=
  let p : Node := ⟨"run_code", ⟨rootId⟩, none, ⟨rootId⟩⟩
  match m with
  | .native => [{ p with name := "probe_leaf" }]
  | .standardPtc => p :: chain p [(1, "probe_leaf")]
  | .composed => p :: chain p [(1, "outer_program"), (1, "inner_program"), (1, "probe_leaf")]
  | .deeper => p :: chain p [(1, "outer_program"), (1, "middle_program"), (1, "inner_program"), (1, "probe_leaf")]

structure Lane where
  session : Model.SessionId
  agent : Nat
  toolSet : Nat
  starts : List Node
  finishes : List Node
  body : Delivery
  model : Delivery
  disk : Delivery
  deriving FromJson

structure ConcurrentCallObservation where
  a : Lane
  b : Lane
  entered : List Model.SessionId
  completed : List Model.SessionId
  deriving FromJson

def laneMatches (m : CompositionMode) (l : Lane) (payload : String) : Bool :=
  let nodes := tree m
  let leafId := (nodes.getLast?.map Node.callId).getD ⟨""⟩
  decide (l.starts = nodes ∧ l.finishes = nodes.reverse ∧
    l.body = ⟨l.session, leafId, payload⟩ ∧
    l.model = ⟨l.session, ⟨rootId⟩, payload⟩ ∧ l.disk = l.model)

def valid (m : CompositionMode) (o : ConcurrentCallObservation) : Bool :=
  decide (o.a.session ≠ o.b.session ∧ o.a.agent ≠ o.b.agent ∧ o.a.toolSet ≠ o.b.toolSet ∧
    o.a.agent > 0 ∧ o.b.agent > 0 ∧ o.a.toolSet > 0 ∧ o.b.toolSet > 0 ∧
    o.entered = [o.a.session, o.b.session] ∧ o.completed = [o.b.session, o.a.session]) &&
    laneMatches m o.a "RESULT_ALPHA" && laneMatches m o.b "RESULT_BRAVO"

def judge (mode : CompositionMode) (o : ConcurrentCallObservation) : Option String :=
  if valid mode o then none else some "cross-session result, invalid lineage, or missing overlap"

def predict (mode : CompositionMode) := tree mode

def laneSteps (m : CompositionMode) : List Json :=
  let lineage := tree m
  let lane := fun (done_ : Bool) => Json.mkObj [("starts",toJson lineage),
    ("finishes",toJson (if done_ then lineage.reverse else []))]
  [[lane false], [lane false,lane false], [lane false,lane true], [lane true,lane true]].map toJson

/-- Forget the turn/step and all but the immediate parent when reading the PTC journal. -/
def asNode (p : Model.PtcCursor) : Node :=
  ⟨p.name, p.current.callId, p.ancestors.head?.map (·.callId), p.root⟩

def pathMachine (p : Node) : Smh.Machine Node (Nat × String) :=
  ⟨p, fun n e => descend n e.1 e.2⟩

/-- Latest observed nested entry of a live occurrence. The first entry
    inherits its parent token from the boundary; later entries use the previous
    token. The root ID is read from the declared slot. -/
def lastNestedEntry (k : Model.CardOccurrence) (boundary : Nat) (s : Model.SessionState) :
    Option (Model.ToolCallId × Nat × Nat) := do
  let slot ← s.runs k
  guard (Model.liveOccurrence s k)
  let current :: prior := (s.surfaces k).tokens | none
  return (slot.root,prior.head?.getD boundary,current)

end Unit27
