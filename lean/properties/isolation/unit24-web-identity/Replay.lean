import Smh
import Unit24

def main (args : List String) : IO Unit :=
  match args with
  | ["--web-stages"] => Smh.serve Unit24.ownerStages
  | ["--routeSteps"] => Smh.serve Unit24.routeSteps
  | ["--peer"] => Smh.serve Unit24.peerDecisions
  | ["--interaction"] => Smh.serve Unit24.interactionSteps
  | [] => Smh.serveJudge Unit24.judge
  | ["--web-files"] => Smh.serve Unit24.webFiles
  | ["--policy"] => Smh.serve Unit24.policyView
  | _ => throw (IO.userError "unknown mode")
