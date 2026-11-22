import Smh
import Unit31

def main (args : List String) : IO Unit :=
  if args = ["--rejection"] then Smh.serveJudge Unit31.judgeRejection else Smh.serveJudge Unit31.judge
