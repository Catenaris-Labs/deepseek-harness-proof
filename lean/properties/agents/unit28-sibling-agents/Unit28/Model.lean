import Model
import Lean.Data.Json


/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Unit28

attribute [local simp] Model.scopedRows

local instance : FromJson Model.InvocationKey := ⟨Model.decodeInvocationKey "child"⟩

structure ChildCallResult where
  key : Model.InvocationKey
  value : String
  failed : Model.ToolResultFailed
  deriving FromJson, DecidableEq

/-- Pair a tool result with the invocation in its originating child's log. -/
def matching (k : Model.InvocationKey) (log : List ChildCallResult) := Model.scopedRows ChildCallResult.key k log

structure Notice where
  sender : Model.SessionId
  value : String
  deriving FromJson, DecidableEq, ToJson

def notice (r : ChildCallResult) : Notice := ⟨r.key.sessionId, r.value⟩

/-- Replay completion events in arrival order. A child reads its own journal;
    its parent is notified of every completion with the original sender. -/
structure Mailbox where
  results : List ChildCallResult := []
  notices : List Notice := []

def receive (s : Mailbox) (r : ChildCallResult) : Mailbox :=
  ⟨s.results ++ [r], s.notices ++ [notice r]⟩

structure Child where
  session : Model.SessionId
  parent : Model.SessionId
  guard : Model.InvocationKey
  body : ChildCallResult
  auditCall : Model.InvocationKey
  auditResult : ChildCallResult
  modelResult : ChildCallResult
  deriving FromJson

inductive Case | bothSuccess | mixed deriving FromJson, DecidableEq

def shared := "unit28-same"

def expected (c : Child) (label : String) (failed : Bool) : ChildCallResult :=
  ⟨⟨c.session, ⟨shared⟩⟩, "VALUE_" ++ label ++ (if failed then "_ERROR" else "_OK"), failed⟩

structure SiblingCallObservation where
  parent : Model.SessionId
  a : Child
  b : Child
  entered : List Model.SessionId
  finished : List Model.SessionId
  diskNotices : List Notice
  parentModelNotices : List Notice
  deriving FromJson

def predict (s : Case) : List Notice :=
  let a : ChildCallResult := ⟨⟨⟨"ALPHA"⟩, ⟨shared⟩⟩, "VALUE_ALPHA_OK", false⟩
  let failed := s == .mixed
  let b : ChildCallResult := ⟨⟨⟨"BRAVO"⟩, ⟨shared⟩⟩, if failed then "VALUE_BRAVO_ERROR" else "VALUE_BRAVO_OK", failed⟩
  let order := if failed then [a,b] else [b,a]
  (order.foldl receive {}).notices

structure Settlement where
  sender : Model.SessionId
  callId : Model.ToolCallId
  text : String
  failed : Model.ToolResultFailed
  deriving FromJson

/-- Results may share a call ID. Each notification retains its sender after
    folding the completions in arrival order. -/
def noticesAfter (events : List Settlement) : List (List Notice) := go {} events
where
  go (box : Mailbox) : List Settlement → List (List Notice)
    | [] => []
    | e :: rest =>
      let next := receive box ⟨⟨e.sender,e.callId⟩,e.text,e.failed⟩
      next.notices :: go next rest

def laneSteps (s : Case) : List Json :=
  let order := predict s
  ([(0,false),(1,false),(2,false)] : List (Nat × Bool)).map fun (n, _) =>
    let notified := order.take n
    let lane := fun (label : String) =>
      let own := notified.filter (fun x => x.sender == ⟨label⟩)
      Json.mkObj [("starts",toJson ["unit28-same"]), ("results",toJson (own.map fun _ => "unit28-same")),
        ("values",toJson (own.map Notice.value))]
    Json.mkObj [("lanes",toJson (["ALPHA","BRAVO"].map lane)), ("notices",toJson notified),
      ("signals",toJson (([] : List String)))]

end Unit28
