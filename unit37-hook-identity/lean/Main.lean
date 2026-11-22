import Smh
import Unit37

def main : IO Unit := Smh.serveJudge fun (mode : String) (trace : Unit37.Trace) =>
  if mode.startsWith "direct/" then Unit37.Attribution.directEvidence (mode.drop 7).toString trace
  else Unit37.judge mode trace
