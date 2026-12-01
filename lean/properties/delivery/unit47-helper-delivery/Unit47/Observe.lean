import Unit47.Model

/-! The semantic model's prediction of the Web helper download for one link state: the
frames of `browserTransfer`, the helper's reply and the delivered bytes `expectedArtifact`
gives. Digests are reported by origin: `source` for the helper's file, `host` for the
Host's same-path copy. -/

open Lean

namespace Unit47

structure ObserveInput where
  transport : String
  mode : String
  deriving FromJson

def observe (i : ObserveInput) : Json :=
  let input : DownloadInput := ⟨"source", "host", i.mode == "online"⟩
  let origin (d : Option String) : Json := match d with | some x => toJson x | none => Json.null
  let delivered := expectedArtifact input
  let frames := (browserTransfer input).map fun f =>
    let d := (f.getObjValAs? (Option String) "digest").toOption.join
    f.setObjVal! "digest" (origin d)
  Json.mkObj [("frames", Json.arr frames.toArray), ("reply", origin delivered), ("received", origin delivered),
    ("reads", toJson (1 : Nat)), ("helperProcess", toJson true), ("hostCopyUnchanged", toJson true),
    ("feedback", toJson delivered.isNone), ("downloads", toJson delivered.toList.length)]

end Unit47
