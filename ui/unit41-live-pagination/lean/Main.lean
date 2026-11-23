import Smh
import Unit41

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit41.judge
  | ["--windows"] => Smh.serve Unit41.windows
  | ["--redelivery"] => Smh.serve Unit41.deliveryTrace
  | ["--web-pages"] => Smh.serve Unit41.webPages
  | _ => throw (IO.userError "unknown mode")
