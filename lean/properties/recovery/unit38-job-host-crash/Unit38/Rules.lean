import Lean.Data.Json

/-! Independent judge for J1–J4 of `spec/recovery/unit38-job-host-crash.md` on the Web
job-crash observation of `evidence/recovery/unit38-job-host-crash/job-crash.e2e.ts`. It
reads the job outcome and the observation and does not use the semantic model.

Fixture facts: the producer writes `U38_SAVED` (`read`) before the Turn is stopped and
`U38_TAIL` (`ring`) after; `wide` adds 4,096 bytes to the tail, beyond the default
inline notice limit. The model reads the first chunk through `job_output` (call
`u38-read`); the job is started by call `u38-start`. Job ID and owner are reported as
matching or not; Hosts as `first`, `second`, `third`. -/

open Lean

namespace Unit38.Rules

structure Input where
  mode : String
  wide : Bool
  deriving FromJson

abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def arr (j : Json) : List Json := (j.getArr?.toOption.map Array.toList).getD []
def str (s : String) : Json := Json.str s
def strs (xs : List String) : Json := Json.arr (xs.map Json.str).toArray
def nat (n : Nat) : Json := toJson n
def yes : Json := toJson true
def no : Json := toJson false

/-- J2: the job's own settlement, if the producer or a kill settled it before the crash. -/
def ownSettlement (i : Input) : Option (String × String) :=
  match i.mode with
  | "completed" => some ("producer", "completed")
  | "killed" => some ("kill", "killed")
  | _ => none

def settlementOk (s : Json) (cause status : String) (reported : Bool) : Bool :=
  get s "cause" == str cause && get s "status" == str status && get s "producerReported" == toJson reported &&
    get s "sameRegistration" == yes && get s "afterStart" == yes &&
    (reported || get s "detailInterrupted" == yes)

/-- J2: identity, the read output and the notice tail as recorded before the crash. -/
def recordOk (i : Input) (f : Json) (interrupted : Bool) : Bool :=
  let notice := if i.mode == "running" || i.wide then [] else ["ring"]
  get f "registrations" == nat 1 && get f "id" == yes && get f "owner" == yes &&
    get f "toolCall" == strs ["u38-start", "u38-start"] &&
    get f "readCalls" == Json.arr #[yes] && get f "reads" == Json.arr #[yes] && get f "saved" == strs ["read"] &&
    get f "noticeOutput" == strs notice && get f "tailStored" == toJson (!notice.isEmpty) &&
    (i.mode == "running" || get f "noticesNameJob" == Json.arr #[yes]) &&
    match ownSettlement i, arr (get f "settlements") with
    | some (cause, status), [s] => settlementOk s cause status true
    | none, [] => !interrupted
    | none, [s] => interrupted && settlementOk s "interrupted" "failed" false
    | _, _ => false

/-- J1: stopping the Turn leaves the job running; its later output is followed live. -/
def j1 (i : Input) (o : Json) : Bool :=
  let f := get o "follow"
  get o "afterStop" == str "running" && get o "cancelled" == Json.mkObj [("accepted", yes)] &&
    get f "error" == Json.null && get f "views" == yes &&
    (match arr (get f "chunks") with
      | [a, b] => get a "markers" == strs ["read"] && get b "markers" == strs ["ring"] &&
          get a "channel" == str "stdout" && get b "channel" == str "stdout"
      | _ => false) &&
    match i.mode with
    | "running" => get f "status" == str "running" && get o "turnEnds" == strs ["aborted"]
    | "killed" => get f "status" == str "killed" &&
        get o "killed" == Json.mkObj [("outcome", str "requested")] && get o "turnEnds" == strs ["aborted", "completed"]
    | _ => get f "status" == str "completed" && get o "turnEnds" == strs ["aborted", "completed"]

def j2 (i : Input) (o : Json) : Bool := get o "readSaved" == yes && recordOk i (get o "disk") false

/-- J3 on each cold boot: a job that had only a registration at the crash gets one
`interrupted` settlement when the Session is adopted, and no further one at the next boot. -/
def coldSettled (i : Input) (first : Bool) (c : Json) : Bool :=
  let running := i.mode == "running"
  get c "sameRepair" == yes &&
    get c "repairs" == nat (if running then 1 else 0) &&
    get c "servedRepairs" == nat (if running && !first then 1 else 0) &&
    get c "diskRepairs" == nat (if running && !first then 1 else 0) &&
    recordOk i (get c "history") (running && !first)

def j3 (i : Input) (o : Json) : Bool :=
  match arr (get o "cold") with | [a, b] => coldSettled i true a && coldSettled i false b | _ => false

/-- J4 on each cold boot: no live job, the old prefix kept, the producer not rerun and no
new model request. -/
def coldLive (c : Json) : Bool :=
  get c "complete" == yes && get c "prefixKept" == yes && get c "listed" == no && get c "rosterEmpty" == yes &&
    get c "followMissing" == yes && get c "killMissing" == yes && get c "running" == no &&
    get c "retried" == Json.mkObj [("accepted", yes)]

def j4 (o : Json) : Bool :=
  (match arr (get o "cold") with | [a, b] => coldLive a && coldLive b | _ => false) &&
    get o "runs" == Json.arr #[Json.arr #[str "first", yes]] && get o "processes" == nat 3 &&
    get o "requestsAfterCrash" == nat 0 && get o "providerErrors" == Json.arr #[] &&
    (arr (get o "frames")).all (fun f => get f "runs" == Json.arr #[Json.arr #[str "first", yes]] &&
      get f "saved" == strs ["read"])

def Spec (i : Input) (o : Answer) : Prop := (j1 i o && j2 i o && j3 i o && j4 o) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit38.Rules
