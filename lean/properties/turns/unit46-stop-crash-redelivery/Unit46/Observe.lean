import Unit46.Model

/-! The semantic model's prediction of the Web redelivery observation for one
interleaving. Checkpoints come from `checkpoints` on the operation list; each carries
its operation and the fact that every user message is the original. A stop before
the drain recovers as unknown and interrupted, after it as aborted; the tool runs once. -/

open Lean

namespace Unit46

structure ObserveInput where
  mode : String
  deriving FromJson

def observe (i : ObserveInput) : Json := Id.run do
  let settled := i.mode == "settled"
  let ops := ["deliver", "disconnect", "deliver", "stop"] ++ (if settled then ["drain"] else []) ++
    ["crash", "reconnect", "deliver", "crash", "reconnect", "deliver"]
  let some steps := (fromJson? (toJson ops) : Except String (List RedeliveryInput)).toOption | return Json.null
  let frames := (List.zip ops (checkpoints steps)).map fun (op, f) =>
    (f.setObjVal! "op" (toJson op)).setObjVal! "sameMessage" (toJson true)
  let code := if settled then "ABORTED" else "TOOL_OUTCOME_UNKNOWN"
  let ending := if settled then "aborted" else "interrupted"
  let reopened := Json.mkObj [("prefixKept", toJson true), ("sameUsers", toJson true), ("users", toJson (1 : Nat)),
    ("code", toJson code), ("ends", toJson [ending])]
  return Json.mkObj [
    ("receipts", toJson (List.replicate 5 (Json.mkObj [("accepted", toJson true)]))),
    ("frames", toJson frames),
    ("beforeCrash", Json.mkObj [("users", toJson (1 : Nat)), ("code", if settled then toJson "ABORTED" else Json.null),
      ("ends", toJson (if settled then ["aborted"] else ([] : List String)))]),
    ("reopened", toJson [reopened, reopened]), ("calls", toJson (1 : Nat)),
    ("results", toJson [Json.mkObj [("sameCall", toJson true), ("linked", toJson true), ("code", toJson code)]]),
    ("effects", toJson [[toJson "first", toJson "u39-old"]]), ("modelRequests", toJson (1 : Nat)),
    ("providerErrors", toJson ([] : List String))]

end Unit46
