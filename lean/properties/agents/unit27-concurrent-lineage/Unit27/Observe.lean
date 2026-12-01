import Unit27.Model

/-! The semantic model's prediction of the whole Web observation for one composition mode:
both Sessions start the call tree of `tree`, B is released first, then A. Sessions are
named `A` and `B`; agent and tool-set references are numbered in first-seen order. -/

open Lean

namespace Unit27

def nodeJson (n : Node) : Json :=
  Json.mkObj [("name", toJson n.name), ("callId", toJson n.callId), ("parent", toJson n.parent), ("root", toJson n.root)]

def finishJson (label : String) (n : Node) : Json :=
  nodeJson n |>.setObjVal! "payload" (toJson s!"RESULT_{label}") |>.setObjVal! "isError" (toJson false)

def laneJson (m : CompositionMode) (label : String) (finished : Bool) : Json :=
  Json.mkObj [("starts", toJson ((tree m).map nodeJson)),
    ("finishes", toJson (if finished then (tree m).reverse.map (finishJson label) else []))]

def checkpointJson (lanes : List Json) (entered completed : List String) : Json :=
  Json.mkObj [("lanes", toJson lanes), ("entered", toJson entered), ("completed", toJson completed)]

def finalLane (m : CompositionMode) (session label : String) (agent toolSet : Nat) : Json :=
  let nodes := tree m
  let payload := s!"RESULT_{label}"
  let leaf := (nodes.getLast?.map Node.callId).getD ⟨""⟩
  Json.mkObj [("session", toJson session), ("agent", toJson agent), ("toolSet", toJson toolSet),
    ("starts", toJson (nodes.map nodeJson)), ("finishes", toJson (nodes.reverse.map (finishJson label))),
    ("outputs", toJson [Json.mkObj [("callId", toJson rootId), ("payload", toJson payload)]]),
    ("guards", toJson (nodes.map fun n => Json.mkObj [("name", toJson n.name), ("callId", toJson n.callId),
      ("root", toJson n.root), ("agent", toJson true), ("toolSet", toJson true), ("parent", toJson true)])),
    ("body", Json.mkObj [("session", toJson session), ("callId", toJson leaf), ("payload", toJson payload)]),
    ("model", Json.mkObj [("callId", toJson rootId), ("payload", toJson payload), ("isError", toJson false)]),
    ("foreignShown", toJson (0 : Nat))]

structure ObserveInput where
  mode : CompositionMode
  deriving FromJson

def observe (i : ObserveInput) : Json :=
  let m := i.mode
  let path := toJson ((tree m).map fun n => [toJson n.callId, toJson n.name, toJson n.root])
  Json.mkObj [
    ("paths", Json.mkObj [("A", path), ("B", path)]),
    ("checkpoints", toJson [
      checkpointJson [laneJson m "ALPHA" false] ["A"] [],
      checkpointJson [laneJson m "ALPHA" false, laneJson m "BRAVO" false] ["A", "B"] [],
      checkpointJson [laneJson m "ALPHA" false, laneJson m "BRAVO" true] ["A", "B"] ["B"],
      checkpointJson [laneJson m "ALPHA" true, laneJson m "BRAVO" true] ["A", "B"] ["B", "A"]]),
    ("whileHeld", Json.mkObj [("alphaReplied", toJson false), ("alphaBody", toJson false)]),
    ("a", finalLane m "A" "ALPHA" 1 2), ("b", finalLane m "B" "BRAVO" 3 4),
    ("distinctTokens", toJson true)]

end Unit27
