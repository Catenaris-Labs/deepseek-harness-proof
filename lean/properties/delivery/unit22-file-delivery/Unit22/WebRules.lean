import Lean.Data.Json

/-! Independent judge for D1–D4 of `spec/delivery/unit22-file-delivery.md` on the Web
observations of `evidence/delivery/unit22-file-delivery/file-delivery.e2e.ts`. It reads
the case and the observation and does not use the semantic model.

Fixture facts (`delivery`): Session A presents `report.txt` ("A first delivery") in turn
1 by call `u22-present-A1`, `second.txt` ("A second delivery") in turn 2 by
`u22-present-A2`, and a missing `missing.txt` in turn 3 by `u22-present-A3`; Session B
presents its own `report.txt` ("B first delivery") in turn 1 by `u22-present-B1`. A's
`report.txt` is then rewritten to `A current bytes\n`; B's holds `B original bytes\n`;
A's `second.txt` is deleted. The Host is killed and booted again. Turn 1 of A also
changed `report.txt`, announced by `workspace/changes`. `disabled`: the present plugin is
not installed and Session A's model calls `present` anyway. -/

open Lean

namespace Unit22.WebRules

structure Input where
  case : String
  deriving FromJson

abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def arr (j : Json) : List Json := (j.getArr?.toOption.map Array.toList).getD []
def yes : Json := toJson true
def nat (n : Nat) : Json := toJson n

def file (path description : String) : Json :=
  Json.mkObj [("path", Json.str path), ("description", Json.str description)]

def declaration (session : String) (turn : Nat) (call : String) (f : Json) : Json :=
  Json.mkObj [("owner", Json.mkObj [("session", Json.str session), ("turn", nat turn)]),
    ("callId", Json.str call), ("files", Json.arr #[f])]

def aReport := file "report.txt" "A first delivery"
def aSecond := file "second.txt" "A second delivery"
def bReport := file "report.txt" "B first delivery"

/-- D1 D3: one declaration per successful call under its own session, turn and call;
the failed call declares nothing. -/
def declared : Json := Json.arr #[declaration "A" 1 "u22-present-A1" aReport,
  declaration "A" 2 "u22-present-A2" aSecond, declaration "B" 1 "u22-present-B1" bReport]

def d1 (o : Json) : Bool :=
  get o "declarations" == declared && get o "firstCards" == Json.arr #[aReport] &&
    get o "secondCards" == Json.arr #[aSecond] && get o "otherCards" == Json.arr #[bReport]

/-- D2: opening and downloading read the current bytes in the owning workspace; a
removed file is reported missing and cannot be downloaded. -/
def d2 (o : Json) : Bool :=
  get o "opened" == Json.str "A current bytes\n" && get o "downloaded" == Json.str "A current bytes\n" &&
    get o "otherDownloaded" == Json.str "B original bytes\n" && get o "missingOpenStatus" == nat 404 &&
    get o "missingOpenReported" == yes && get o "missingDownloadDisabled" == yes

/-- D3: a call that cannot find its file fails and leaves no card. -/
def d3 (o : Json) : Bool :=
  get o "failedCards" == Json.arr #[] && get o "missingToolError" == Json.str "FS_NOT_FOUND"

/-- D4: the restarted Host restores the same declarations and cards without asking the
model, keeps reading current bytes, keeps the announcement but not the change list. -/
def d4 (o : Json) : Bool :=
  get o "coldDeclarations" == declared && get o "coldFirstCards" == Json.arr #[aReport] &&
    get o "coldSecondCards" == Json.arr #[aSecond] && get o "coldOtherCards" == Json.arr #[bReport] &&
    get o "coldDownloaded" == Json.str "A current bytes\n" && get o "coldMissingReported" == yes &&
    get o "coldModelRequests" == nat 0 && get o "liveChanges" == Json.arr #[Json.str "report.txt"] &&
    get o "announcementPreserved" == yes && get o "coldSummaryStatus" == nat 404 &&
    get o "coldChangeCardCount" == nat 0

/-- D3: without the present tool, the call fails visibly with no declaration or card. -/
def disabled (o : Json) : Bool :=
  get o "advertised" == toJson false && get o "toolError" != Json.null && get o "failureShown" == yes &&
    get o "declarations" == Json.arr #[] && get o "cards" == Json.arr #[]

def Spec (i : Input) (o : Answer) : Prop :=
  (if i.case == "disabled" then disabled o else d1 o && d2 o && d3 o && d4 o) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit22.WebRules
