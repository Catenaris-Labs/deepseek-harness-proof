import Smh
import Unit49
import Unit49.Rules

def main (args : List String) : IO Unit :=
  match args with
  | ["--lineage"] => Smh.serve Unit49.lineagePair
  | ["--fixed-view"] => Smh.serve Unit49.NativeResolution.selectionFrames
  | ["--checkpoints"] => Smh.serve Unit49.DispatchBinding.check
  | ["--contract"] => Smh.serve Unit49.contractSteps
  | ["judge-contract"] => Smh.serveSpec Unit49.Rules.ContractSpec
  | ["judge-lineage"] => Smh.serveSpec Unit49.Rules.LineageSpec
  | ["judge-fixed-view"] => Smh.serveSpec Unit49.Rules.ViewSpec
  | _ => throw (IO.userError "usage: unit49-judge --contract | --lineage | --checkpoints | --fixed-view")
