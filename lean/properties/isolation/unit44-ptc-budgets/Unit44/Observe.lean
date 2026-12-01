import Unit44.Model

/-! The semantic model's prediction of the runtime budget observations: a configured run
(`fits`, `overflow`, `deadline`, `tight-deadline`) settles as `checkRun` requires with the
diagnostic charge `diagnosticCharge` gives; `late-callback` follows `callbackStages`. -/

open Lean

namespace Unit44

structure ObserveInput where
  engine : String
  mode : String
  deriving FromJson

def observe (i : ObserveInput) : Json :=
  if i.mode == "late-callback" then
    let rows := callbackStages [.enterOld, .expire, .enterFresh, .releaseOld, .releaseFresh]
    let last := rows.getLastD Json.null
    Json.mkObj [("stages", Json.arr (rows.map fun r => r.getObjValD "calls").toArray),
      ("expiredError", toJson "timeout"), ("doneError", Json.null), ("outputs", last.getObjValD "output")]
  else
    let timedOut := i.mode == "deadline" || i.mode == "tight-deadline"
    let cap := if i.mode == "deadline" then 256 else 64
    let retained := i.engine == "vm-script"
    let emitted := if timedOut then "began\n" else if i.mode == "fits" then "hello\n"
                   else String.ofList (List.replicate 128 'x') ++ "\n"
    let schedule := [RunEvent.callback "before", .print emitted] ++ (if timedOut then [.deadline] else []) ++ [.callback "after"]
    let program := schedule.foldl advance {}
    let charge := if timedOut then diagnosticCharge cap (executionTimeout (if timedOut then 750 else 3000) retained false) else 0
    let text := budgetedText cap charge program.printed
    Json.mkObj [("text", toJson text), ("truncated", toJson (text != emitted)), ("calls", toJson program.calls),
      ("error", toJson (if program.timedOut then "timeout" else "success")), ("fresh", toJson "fresh\n"),
      ("terminalBytes", toJson charge)]

end Unit44
