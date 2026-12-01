import Unit22.Model

/-! The semantic model's prediction of the Web delivery observations: the declarations
and cards `declare`, `cards` and `restart` give for the fixture's four `present` calls,
current bytes read through `workspaceSource`, and the facts `judgeDelivery` and
`judgeDisabled` accept. -/

open Lean

namespace Unit22

structure ObserveInput where
  case : DeliveryInput
  deriving FromJson

def fileJson (f : File) : Json := toJson f
def declarationJson (d : Declaration) : Json := Json.mkObj [
  ("owner", Json.mkObj [("session", toJson d.owner.session), ("turn", toJson d.owner.turn)]),
  ("callId", toJson d.callId), ("files", Json.arr (d.files.map fileJson).toArray)]

def observe (i : ObserveInput) : Json :=
  match i.case with
  | .disabled => Json.mkObj [("advertised", toJson false), ("toolError", toJson "UNKNOWN_TOOL"),
      ("failureShown", toJson true),
      ("declarations", Json.arr ((declare ⟨⟨"A"⟩, 1⟩ ⟨"u22-present-OFF"⟩ .unavailable).map declarationJson).toArray),
      ("cards", Json.arr #[])]
  | .delivery =>
    let a1 : Owner := ⟨⟨"A"⟩, 1⟩
    let a2 : Owner := ⟨⟨"A"⟩, 2⟩
    let a3 : Owner := ⟨⟨"A"⟩, 3⟩
    let b1 : Owner := ⟨⟨"B"⟩, 1⟩
    let aFile : File := ⟨"report.txt", "A first delivery"⟩
    let aNext : File := ⟨"second.txt", "A second delivery"⟩
    let bFile : File := ⟨"report.txt", "B first delivery"⟩
    let saved := declare a1 ⟨"u22-present-A1"⟩ (.success [aFile])
      ++ declare a2 ⟨"u22-present-A2"⟩ (.success [aNext])
      ++ declare a3 ⟨"u22-present-A3"⟩ .failure
      ++ declare b1 ⟨"u22-present-B1"⟩ (.success [bFile])
    let host : Host := { durable := saved, changeAnnouncements := [a1], liveChanges := [(a1, [aFile.path])] }
    let cold := (restart host).durable
    let sources := [((a1.session, aFile.path), "A current bytes\n"), ((b1.session, bFile.path), "B original bytes\n")]
    let bytes (o : Owner) (path : String) := toJson ((readCurrent (workspaceSource o.session path sources)).toOption)
    let cardsOf (o : Owner) (log : List Declaration) := Json.arr ((cards o log).map fileJson).toArray
    let summary := (restart host).liveChanges.lookup a1
    Json.mkObj [
      ("declarations", Json.arr (saved.map declarationJson).toArray),
      ("coldDeclarations", Json.arr (cold.map declarationJson).toArray),
      ("firstCards", cardsOf a1 saved), ("secondCards", cardsOf a2 saved), ("otherCards", cardsOf b1 saved),
      ("failedCards", cardsOf a3 saved), ("coldFirstCards", cardsOf a1 cold), ("coldSecondCards", cardsOf a2 cold),
      ("coldOtherCards", cardsOf b1 cold),
      ("opened", bytes a1 aFile.path), ("downloaded", bytes a1 aFile.path),
      ("otherDownloaded", bytes b1 bFile.path), ("coldDownloaded", bytes a1 aFile.path),
      ("missingOpenStatus", toJson (404 : Nat)), ("missingOpenReported", toJson true),
      ("missingDownloadDisabled", toJson true), ("coldMissingReported", toJson true),
      ("missingToolError", toJson "FS_NOT_FOUND"), ("liveChanges", toJson [aFile.path]),
      ("coldSummaryStatus", toJson (if summary.isSome then 200 else (404 : Nat))),
      ("coldChangeCardCount", toJson (if summary.isSome then 1 else (0 : Nat))),
      ("announcementPreserved", toJson ((restart host).changeAnnouncements.contains a1)),
      ("coldModelRequests", toJson (0 : Nat))]

end Unit22
