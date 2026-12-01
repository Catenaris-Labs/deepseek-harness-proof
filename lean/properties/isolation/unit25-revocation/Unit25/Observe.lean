import Unit25.Model

/-! The semantic model's prediction of the Web job observation (V2 V3): the stages
`producer` gives for the owner's running job before the viewer is revoked, after it, and
after the job completes, with the facts `checkJob` accepts. The job ID is reported only
as whether each stage names the started job. -/

open Lean

namespace Unit25

structure ObserveInput where
  case : String
  deriving FromJson

def observe (_ : ObserveInput) : Json :=
  let id : Model.JobId := ⟨"job"⟩
  let stages := (producer id).map fun row =>
    let row := row.setObjVal! "sameJob" (toJson (row.getObjValD "id" == toJson id))
    match row with
    | .obj kvs => Json.obj (kvs.erase "id")
    | other => other
  let final := complete ⟨⟨.running, ["U25_RUN"]⟩, id⟩ "U25_END"
  Json.mkObj [("stages", Json.arr stages.toArray), ("viewerBefore", toJson ["U25_RUN"]),
    ("oldStreamDenied", toJson true), ("newStreamDenied", toJson true),
    ("ownerFinalStatus", toJson "completed"), ("ownerOutput", toJson final.output),
    ("sameFinalJob", toJson true), ("exitCode", toJson (0 : Nat)), ("effects", toJson (1 : Nat))]

end Unit25
