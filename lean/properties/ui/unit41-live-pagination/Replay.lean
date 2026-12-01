import Smh
import Unit41
import Unit41.Rules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit41.judge
  | ["--windows"] => Smh.serve Unit41.windows
  | ["--redelivery"] => Smh.serve Unit41.deliveryTrace
  | ["--web-pages"] => Smh.serve Unit41.webPages
  | ["judge-windows"] => Smh.serveSpec Unit41.Rules.WindowsSpec
  | ["judge-redelivery"] => Smh.serveSpec Unit41.Rules.RedeliverySpec
  | _ => throw (IO.userError "unknown mode")
