import Unit39.Model

/-! The semantic model's prediction of the Web torn-result observation for one approval
mode: the frames of `lifecycle`, the recovered result slot `recoverRows` gives for the
retained prefix, and the facts `judge` accepts. A result's source is reported as `call`
when it cites the original `tool/call`; Hosts as `first`, `second`. -/

open Lean

namespace Unit39

structure ObserveInput where
  mode : String
  deriving FromJson

def observe (i : ObserveInput) : Json :=
  let keep := i.mode == "preserve"
  let id : Model.ToolCallId := ⟨"u39-old"⟩
  let saved : Option Stored := if keep then some ⟨id, 0, .success⟩ else none
  let rows := saved.toList.map Record.complete ++ [Record.fragment]
  let r := recoverRows id 0 rows
  let stored (s : Stored) := Json.mkObj [("callId", toJson s.callId), ("source", toJson "call"),
    ("outcome", toJson (if s.outcome == .success then "success" else "unknown"))]
  let allow := i.mode == "allow"
  Json.mkObj [
    ("frames", toJson (lifecycle i.mode)), ("saved", match saved with | some s => stored s | none => Json.null),
    ("passive", stored r), ("persisted", stored r), ("lastBoot", stored r),
    ("oldGranted", toJson true), ("freshDistinct", toJson (!keep)),
    ("decisions", toJson (["allowed-once"] ++ (if keep then [] else [if allow then "allowed-once" else "rejected"]))),
    ("beforeWake", toJson (1 : Nat)), ("beforeAnswer", toJson (1 : Nat)),
    ("executions", toJson (["u39-old"] ++ (if allow then ["u39-new"] else []))),
    ("hosts", toJson (["first"] ++ (if allow then ["second"] else []))),
    ("sawUnknown", toJson (r.outcome == .unknown)), ("modelRequests", toJson (if keep then 3 else (4 : Nat)))]

end Unit39
