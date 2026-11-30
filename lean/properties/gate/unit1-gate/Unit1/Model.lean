/-
Unit 1: one tool call through the DeepSeek Harness gate (upstream 2e39e70).

Written from `../../../../spec/gate/unit1-gate.md` (rules R1–R8 cite the upstream docs). The definition
`semantics` is what `smh check` runs (Main.lean) and what the theorems are
about. No `sorry`, `partial`, `implemented_by` or `extern`.

`Model.LookupTiming.strict` takes the strict reading of question Q1 (an unregistered tool
fails before any policy, approval or guard runs). `Model.LookupTiming.late` is the second
reading (it fails only when dispatch looks the tool up), as the code comment
says. All theorems except `strict_unknown_not_asked` hold for both.
-/
import Model
import Lean.Data.Json


/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Unit1

inductive GateTool | echo | ghost
  deriving DecidableEq, Repr

inductive Pre | next | allow | deny | cancel | ask
  deriving DecidableEq, Repr

inductive Abort | none | entry | pre | approval | wrapper | body | after
  deriving DecidableEq, Repr

inductive Wrapper | next | short
  deriving DecidableEq, Repr

private def enumOf {α : Type} (what : String) (table : List (String × α)) (j : Json) : Except String α := do
  let s ← j.getStr?
  match table.lookup s with
  | some a => pure a
  | none => throw s!"unknown {what} {s}"

instance : FromJson GateTool := ⟨enumOf "tool" [("echo", .echo), ("ghost", .ghost)]⟩

instance : FromJson Pre := ⟨enumOf "pre"
  [("next", .next), ("allow", .allow), ("deny", .deny), ("cancel", .cancel), ("ask", .ask)]⟩

instance : FromJson Model.ApprovalOutcome := ⟨enumOf "approval"
  [("allowed-once", .decided .allowed), ("rejected", .decided .rejected), ("cancelled", .decided .cancelled),
   ("unavailable", .unavailable)]⟩

instance : FromJson Abort := ⟨enumOf "abort"
  [("none", .none), ("entry", .entry), ("pre", .pre), ("approval", .approval),
   ("wrapper", .wrapper), ("body", .body), ("after", .after)]⟩

instance : FromJson Wrapper := ⟨enumOf "wrapper" [("next", .next), ("short", .short)]⟩

structure GateInput where
  tool : GateTool
  pre : Pre
  approval : Option Model.ApprovalOutcome
  hasAgent : Bool
  guards : List Bool
  abort : Abort
  wrapper : Wrapper
  deriving FromJson

/-- Approval denial codes (R4). -/
inductive ApprovalCode | rejected | cancelled | unavailable
  deriving DecidableEq, Repr

/-- The error a call ends with. `policyDenied` carries the identity the
    pre-execute stub attaches to its `deny` (R2). -/
inductive Err
  | abortedBeforeDispatch
  | aborted
  | unknownTool
  | policyDenied
  | approval (c : ApprovalCode)
  | guard (k : Nat)
  deriving DecidableEq, Repr

structure GateOutput where
  runs : Bool
  asked : Bool
  guardsCalled : Nat
  err : Option Err
  deriving DecidableEq, Repr

def Err.code : Err → Option String
  | .abortedBeforeDispatch => some "ABORTED_BEFORE_DISPATCH"
  | .aborted => some "ABORTED"
  | .unknownTool => some "UNKNOWN_TOOL"
  | .policyDenied => some "POLICY_DENIED"
  | .approval .rejected => some "APPROVAL_REJECTED"
  | .approval .cancelled => some "APPROVAL_CANCELLED"
  | .approval .unavailable => some "APPROVAL_UNAVAILABLE"
  | .guard _ => none

def Err.name : Err → Option String
  | .abortedBeforeDispatch | .aborted => some "AbortError"
  | .unknownTool => some "ToolNotFoundError"
  | .policyDenied => some "PolicyDenied"
  | .approval _ => some "ApprovalError"
  | .guard _ => none

def Err.deniedBy : Err → Option Nat
  | .guard k => some k
  | _ => none

instance : ToJson GateOutput where
  toJson o := Json.mkObj [
    ("runs", toJson o.runs),
    ("asked", toJson o.asked),
    ("guardsCalled", toJson o.guardsCalled),
    ("isError", toJson o.err.isSome),
    ("code", toJson (o.err.bind Err.code)),
    ("name", toJson (o.err.bind Err.name)),
    ("deniedBy", toJson (o.err.bind Err.deniedBy))]

/-- Index of the first denying guard (R5a). -/
def firstDeny : List Bool → Option Nat  -- R5 R5a R5b R5c
  | [] => none
  | true :: _ => some 0
  | false :: t => (firstDeny t).map (· + 1)

/-- Pre-execute policy plus approval (R1–R4, R8b, R8d, R8e). -/
inductive Decision
  | allow
  | deny (e : Err)
  | cancel
  deriving DecidableEq, Repr

/-- The decision, and whether the approval answerer was consulted. -/
def decision (i : GateInput) : Decision × Bool :=  -- R1 R2 R3 R4 R4a R4b R4c R8e
  match i.pre with
  | .next | .allow => (.allow, false)                      -- R1
  | .deny => (.deny .policyDenied, false)                  -- R2
  | .cancel => (.cancel, false)                            -- R3
  | .ask =>
    match i.approval with
    | none => (.deny (.approval .unavailable), false)       -- R4a
    | some a =>
      if i.hasAgent = false then (.deny (.approval .unavailable), false)   -- R4b
      -- R8e: a request whose signal is already aborted is not asked; R8b
      else if i.abort = .pre then (.cancel, false)
      -- R8e: cancellation while asking yields `cancelled`; the caller is cancelled: R8b
      else if i.abort = .approval then (.cancel, true)
      else match a with                                      -- R4c
        | .decided .allowed => (.allow, true)
        | .decided .rejected => (.deny (.approval .rejected), true)
        | .decided .cancelled => (.deny (.approval .cancelled), true)
        | .unavailable => (.deny (.approval .unavailable), true)

/-- After policy, approval and guards allowed the call (R6, R7, R8). -/
def dispatch (i : GateInput) : Bool × Option Err :=  -- R6 R7 R8
  match i.wrapper with
  | .next =>
    if i.abort = .wrapper then (false, some .abortedBeforeDispatch)          -- R8b
    else if i.tool = .ghost then (false, some .unknownTool)                 -- R7
    -- R8c: cancelled in the body, or while the wrapper holds the body's result
    else (true, if i.abort = .body ∨ i.abort = .after then some .aborted else none)
  | .short =>
    if i.tool = .ghost then (false, some .unknownTool)                      -- R7 (code reading)
    else if i.abort = .wrapper ∨ i.abort = .after then (false, some .abortedBeforeDispatch)  -- R8b
    else (false, none)

def semantics (v : Model.LookupTiming) (i : GateInput) : GateOutput :=  -- R8a R8b R8c R8d R8e Q1 Q2
  if i.abort = .entry then ⟨false, false, 0, some .abortedBeforeDispatch⟩   -- R8a
  else if v = .strict ∧ i.tool = .ghost then ⟨false, false, 0, some .unknownTool⟩  -- Q1 strict
  else
    let (d, asked) := decision i
    match d with
    | .deny e => ⟨false, asked, 0, some e⟩
    | .cancel => ⟨false, asked, 0, some .abortedBeforeDispatch⟩
    | .allow =>
      match firstDeny i.guards with
      | some k => ⟨false, asked, k + 1, some (.guard k)⟩                    -- R5, R8d
      | none =>
        if i.abort = .pre then ⟨false, asked, i.guards.length, some .abortedBeforeDispatch⟩
        else
          let (runs, err) := dispatch i
          ⟨runs, asked, i.guards.length, err⟩

/-- Deliberately wrong (R5 broken: an approved call skips the guards). Only
    for showing that the check fails; no theorem is about it. -/
def brokenSemantics (i : GateInput) : GateOutput :=
  if i.pre = .ask ∧ i.approval = some (.decided .allowed) then
    let o := semantics .late { i with guards := [] }
    { o with guardsCalled := 0 }
  else semantics .late i

/-- A client that settles a pending ask on the first guard denial. The
    example exercises feedback into the Host; stop/restart still take the
    ordinary hostJournal path. -/
def guardClient (sid : Model.SessionId) (k : Model.CardOccurrence) (a : Model.ApprovalId) :
    Model.HostClient (Nat × Option Nat) Bool where
  deliver _ _ e := if e.session = sid then (Model.guardInput k e.op).toList else []
  feedback h verdict e :=
    if e.session = sid ∧ (Model.guardInput k e.op).isSome ∧ verdict.2.isSome ∧
       (h sid).asks a = some ⟨k,none⟩ then [⟨sid,.answer a .rejected⟩] else []

end Unit1
