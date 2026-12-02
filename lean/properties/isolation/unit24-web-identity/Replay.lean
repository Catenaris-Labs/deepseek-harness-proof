import Smh
import Unit24
import Unit24.Rules

def main (args : List String) : IO Unit :=
  match args with
  | ["--web-stages"] => Smh.serve Unit24.ownerStages
  | ["--routeSteps"] => Smh.serve Unit24.routeSteps
  | ["--routeSteps", "fixed"] => Smh.serve (Unit24.routeStepsFor true)
  | ["--peer"] => Smh.serve Unit24.peerDecisions
  | ["--interaction"] => Smh.serve Unit24.interactionSteps
  | [] => Smh.serveJudge Unit24.judge
  | ["--web-files"] => Smh.serve Unit24.webFiles
  | ["--policy"] => Smh.serve Unit24.policyView
  | ["judge-interaction"] => Smh.serveSpec Unit24.Rules.InteractionSpec
  | ["judge-peer"] => Smh.serveSpec Unit24.Rules.PeerSpec
  | ["judge-policy"] => Smh.serveSpec Unit24.Rules.PolicySpec
  | ["judge-route-steps"] => Smh.serveSpec Unit24.Rules.RouteSpec
  | _ => throw (IO.userError "unknown mode")
