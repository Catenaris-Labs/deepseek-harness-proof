import Model
import Lean.Data.Json

/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Unit43

inductive Body where | waiting | done deriving DecidableEq

inductive ExternalResult where | pending | aborted | success deriving DecidableEq

def result : Body → Bool → ExternalResult
  | .waiting, _ => .pending
  | .done, true => .aborted
  | .done, false => .success

/-- The external writer's committed effects survive settlement by the harness. -/
def settle (effects : List α) (b : Body) (cancel : Bool) := (effects, result b cancel)

inductive ExternalEvent | cancel | externalWrite (text : String) | exit
  deriving FromJson

structure Run where
  body : Body := .waiting
  cancelled : Bool := false
  effects : Model.EffectMarkers := []
  deriving DecidableEq

def step (s : Run) (e : ExternalEvent) : Run :=
  if s.body = .done then s else
    match e with
    | .cancel => {s with cancelled := true}
    | .externalWrite x => {s with effects := s.effects ++ [x]}
    | .exit => {s with body := .done}

structure ExternalStopTrace where
  pendingEnds : Nat
  pendingResults : Nat
  external : List String
  code : String
  turnEnd : Model.TurnEndKind
  requests : Model.ModelRequestCount
  deriving FromJson

def judge (mode : String) (t : ExternalStopTrace) : Option String := Id.run do
  if !["stop","finish"].contains mode then return some "mode"
  let stopped := mode == "stop"
  if t.pendingEnds != 0 || t.pendingResults != 0 then return some "closed before drain"
  let middle := step ({} : Run) (.externalWrite "before")
  let afterStop := if stopped then step middle .cancel else middle
  let final := step (step afterStop (.externalWrite "after")) .exit
  let (effects,r) := settle final.effects final.body final.cancelled
  if t.external != effects then return some "wrong effects"
  if t.code != (if r == .aborted then "ABORTED" else "success") then return some "wrong result"
  if t.turnEnd != (if stopped then "aborted" else "completed") then return some "wrong terminal"
  if t.requests != (if stopped then 1 else 2) then return some "model resumed"
  return none

def predict (stop : Bool) : Json :=
  let before := step {} (.externalWrite "before")
  let middle := if stop then step before .cancel else before
  let final := step (step middle (.externalWrite "after")) .exit
  Json.mkObj [("aborted", toJson middle.cancelled), ("pending", toJson (result middle.body middle.cancelled == .pending)),
    ("effects", toJson final.effects), ("code", toJson (if result final.body final.cancelled == .aborted then "ABORTED" else "success"))]

def trace (events : List ExternalEvent) : List Json := Id.run do
  let mut run : Run := {}
  let mut rows := []
  for e in events do
    run := step run e
    let r := result run.body run.cancelled
    let codes := match r with
      | .pending => []
      | .success => ["success"]
      | .aborted => ["ABORTED"]
    let ends := match r with
      | .pending => []
      | .success => ["completed"]
      | .aborted => ["aborted"]
    rows := rows ++ [Json.mkObj [("aborted", toJson run.cancelled), ("writes", toJson run.effects),
      ("codes", toJson codes), ("ends", toJson ends)]]
  return rows

def asChild (s : Run) : Model.ChildPhase := match s.body, s.cancelled with
  | .waiting,false => .running | .waiting,true => .stopping
  | .done,false => .completed "" | .done,true => .aborted

end Unit43
