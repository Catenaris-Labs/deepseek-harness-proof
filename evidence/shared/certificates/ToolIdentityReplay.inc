
open Lean
def main (args : List String) : IO Unit := Smh.serve fun (i : Unit4.ArgumentInput) =>
  let (body, logged, observed, rendered, failed, code) :=
    ToolIdentityCertificate.execute (args == ["patched"]) i.pre i.guard i.wrapper i.post
  Json.mkObj [("executedTool", toJson (body.map Prod.fst)), ("executedText", toJson (body.map Prod.snd)),
    ("loggedTool", toJson logged.1), ("loggedText", toJson logged.2),
    ("observedTool", toJson observed.1), ("observedText", toJson observed.2),
    ("renderedText", toJson rendered), ("isError", toJson failed), ("code", toJson code)]
