import Smh
import Unit9
import Unit9.Rules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit9.judge
  | ["--steps"] => Smh.serve Unit9.traceSteps
  | ["--composer"] => Smh.serve Unit9.composer
  | ["judge-gateway"] => Smh.serveSpec Unit9.Rules.Spec
  | _ => throw (IO.userError "usage: unit9-judge [--steps]")
