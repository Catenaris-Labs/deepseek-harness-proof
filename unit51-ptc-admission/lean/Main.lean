import Smh
import Unit51

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit51.judge
  | ["--predict"] => Smh.serve Unit51.predict
  | ["--bindings"] => Smh.serve Unit51.bindingSteps
  | _ => throw (IO.userError "unknown mode")
