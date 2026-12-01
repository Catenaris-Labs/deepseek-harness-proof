import Unit43.Model

/-! The semantic model's prediction of the external-stop observation for one schedule.
Checkpoints come from `trace` on the schedule's operations. A cancellation reaches the
body at once, the Host waits for the external work, and the call settles `ABORTED`
without its value; without a cancellation the call succeeds and the model continues. -/

open Lean

namespace Unit43

structure ObserveInput where
  mode : String
  deriving FromJson

def write (text : String) : Json := Json.mkObj [("externalWrite", Json.mkObj [("text", toJson text)])]

def observe (i : ObserveInput) : Json := Id.run do
  let stop := i.mode != "finish"
  let ops := [write "before"] ++ (if i.mode == "stop" then [toJson "cancel"] else []) ++ [write "after"] ++
    (if i.mode == "stop-after-write" then [toJson "cancel"] else []) ++ [toJson "exit", toJson "cancel"]
  let some steps := (fromJson? (toJson ops) : Except String (List ExternalEvent)).toOption | return Json.null
  return Json.mkObj [
    ("frames", toJson (trace steps)), ("abortedMidway", toJson stop), ("pendingEnds", toJson (0 : Nat)),
    ("pendingResults", toJson (0 : Nat)), ("starts", toJson (1 : Nat)),
    ("results", toJson [Json.mkObj [("linked", toJson true), ("callId", toJson "u43-one"), ("isError", toJson stop),
      ("returned", toJson (!stop)), ("code", toJson (if stop then "ABORTED" else "success"))]]),
    ("ends", toJson [if stop then "aborted" else "completed"]), ("external", toJson ["before", "after"]),
    ("requests", toJson (if stop then 1 else (2 : Nat)))]

end Unit43
