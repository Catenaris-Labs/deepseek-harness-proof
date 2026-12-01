import Smh
import Unit45
import Unit45.Rules
import Unit45.Observe
import Unit45.CardRules

private instance : Lean.FromJson UInt8 where
  fromJson? json := do
    let n ← json.getNat?
    if n < 256 then return n.toUInt8 else throw "expected a byte"

private instance : Lean.ToJson UInt8 where
  toJson b := Lean.toJson b.toNat

private structure FileInput where
  cap : Model.ByteCount
  bytes : List UInt8
  deriving Lean.FromJson

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit45.judge
  | ["--file"] => Smh.serve (fun (i : FileInput) => Unit45.downloadBytes i.cap i.bytes)
  | ["--transfer"] => Smh.serve Unit45.browserTransfer
  | ["--observe"] => Smh.serve Unit45.observe
  | ["judge-observe"] => Smh.serveSpec Unit45.CardRules.Spec
  | ["judge-file"] => Smh.serveSpec Unit45.Rules.Spec
  | _ => throw (IO.userError "usage: unit45-judge [--file]")
