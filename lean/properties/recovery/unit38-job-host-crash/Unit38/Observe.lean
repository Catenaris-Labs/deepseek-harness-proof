import Unit38.Model

/-! The semantic model's prediction of the Web job-crash observation for one job outcome.
Checkpoints come from `historySteps` and the saved, live and notice markers from
`predict`. A stopped Turn leaves the job running; a crash keeps the durable records and
drops the live registry; each cold boot reads the log, then a retried prompt adopts the
Session (`adopt`), which in the fixed fork settles a job that only has a registration as
`interrupted` and in the original records nothing. The producer runs once, in the first
Host. -/

open Lean

namespace Unit38

structure ObserveInput where
  mode : String
  wide : Bool
  deriving FromJson

def settlement (cause status : String) (reported : Bool) : Json := Json.mkObj [
  ("cause", toJson cause), ("status", toJson status), ("producerReported", toJson reported),
  ("detailInterrupted", toJson (!reported)), ("sameRegistration", toJson true), ("afterStart", toJson true)]

def facts (settlements : List Json) (notice : List String) (named : Bool) : Json := Json.mkObj [
  ("registrations", toJson (1 : Nat)), ("id", toJson true), ("owner", toJson true),
  ("toolCall", toJson ["u38-start", "u38-start"]), ("settlements", toJson settlements),
  ("readCalls", toJson [true]), ("reads", toJson [true]), ("saved", toJson ["read"]),
  ("noticeOutput", toJson notice), ("noticesNameJob", toJson (if named then [true] else ([] : List Bool))),
  ("tailStored", toJson (!notice.isEmpty))]

/-- The durable settlement facts of a history: the producer's or the kill's own settlement,
or the `interrupted` one a writable resume recorded. -/
def settlements (h : History) : List Json :=
  match h.settlement with
  | some "completed" => [settlement "producer" "completed" true]
  | some "killed" => [settlement "kill" "killed" true]
  | some "interrupted" => [settlement "interrupted" "failed" false]
  | _ => []

def interruptedCount (h : History) : Nat := if h.settlement == some "interrupted" then 1 else 0

def observeVariant (v : Variant) (i : ObserveInput) : Json := Id.run do
  let some script := (fromJson? (Json.mkObj [("mode", toJson i.mode), ("wide", toJson i.wide)]) :
    Except String JobScript).toOption | return Json.null
  let plan := predict script
  let notice : List String := ((plan.getObjValAs? (List String) "notice").toOption).getD []
  let running := i.mode == "running"
  let terminal := if running then none else some i.mode
  let crashed := step (beforeCrash ⟨"job"⟩ ⟨"session"⟩ terminal i.wide) .crash
  let disk := facts (settlements crashed.history) notice (!running)
  -- Boot 1 reads the crashed log; its retry adopts the Session. Boot 2 reads that log and
  -- adopts again after another crash.
  let first := adopt v crashed
  let second := adopt v (step first .crash)
  -- Only a producer's or a kill's settlement sends a completion notice naming the job.
  let view (h : History) := facts (settlements h) notice (!running)
  let run := toJson [toJson "first", toJson true]
  let frames := (historySteps script).map fun f =>
    f.setObjVal! "runs" (toJson (List.replicate (((f.getObjValAs? Nat "runs").toOption).getD 0) run))
  let boot (read adopted : History) (same : Bool) := Json.mkObj [
    ("complete", toJson true), ("prefixKept", toJson true), ("servedRepairs", toJson (interruptedCount read)),
    ("diskRepairs", toJson (interruptedCount read)), ("diskFacts", toJson (view read == disk)), ("history", view read),
    ("listed", toJson false), ("rosterEmpty", toJson true), ("followMissing", toJson true),
    ("killMissing", toJson true), ("retried", Json.mkObj [("accepted", toJson true)]),
    ("repairs", toJson (interruptedCount adopted)), ("sameRepair", toJson same),
    ("running", toJson false), ("factsAfterRetry", toJson (view adopted == disk))]
  let cold := [boot crashed.history first.history true, boot first.history second.history (first.history == second.history)]
  let status := match i.mode with
    | "running" => "running" | "killed" => "killed" | _ => "completed"
  let chunk (marker : String) (bytes : Nat) := Json.mkObj [("channel", toJson "stdout"),
    ("markers", toJson [marker]), ("bytes", toJson bytes)]
  return Json.mkObj [
    ("accepted", Json.mkObj [("accepted", toJson true)]), ("readSaved", toJson true),
    ("cancelled", Json.mkObj [("accepted", toJson true)]), ("afterStop", toJson "running"),
    ("killed", if i.mode == "killed" then Json.mkObj [("outcome", toJson "requested")] else Json.null),
    ("follow", Json.mkObj [("error", Json.null), ("status", toJson status), ("views", toJson true),
      ("chunks", toJson [chunk "read" 10, chunk "ring" (if i.wide then 4105 else 9)])]),
    ("turnEnds", toJson (if running then ["aborted"] else ["aborted", "completed"])),
    ("requests", toJson (if running then [0, 1, 2] else [0, 1, 2, (2 : Nat)])),
    ("disk", disk), ("frames", toJson frames), ("cold", toJson cold), ("runs", toJson [run]),
    ("processes", toJson (3 : Nat)), ("requestsAfterCrash", toJson (0 : Nat)),
    ("providerErrors", toJson ([] : List String))]

/-- The original's observation (the code under test); `--observe fixed` selects the fork. -/
def observe := observeVariant .original

end Unit38
