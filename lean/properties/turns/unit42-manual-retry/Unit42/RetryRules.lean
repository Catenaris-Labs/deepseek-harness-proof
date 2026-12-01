import Lean.Data.Json

/-! Independent judge for M1–M3 of `spec/turns/unit42-manual-retry.md` on the Web manual
retry observation of `evidence/turns/unit42-manual-retry/manual-retry.e2e.ts`. It reads
the failure order and the observation and does not use the semantic model.

Fixture facts: the user submits `U42_TASK`; automatic retries are off. `timeout`: the
model stream stays silent past the idle limit. `server-first`: the provider answers 503,
then the user stops the ended turn. `stop-first`: the user stops first and the provider
answers 503 after its consumer is gone. Then an empty prompt asks to continue; if
accepted, the same request is repeated, the continuation completes (`U42_DONE`), the same
request is repeated again; finally a fresh empty prompt is tried. Frames report after
each operation the receipt (`null` when nothing was submitted), the logged user and
retry messages, the turn endings and the model request count. The error code that
qualifies is left open (Q42a). -/

open Lean

namespace Unit42.RetryRules

structure Input where
  mode : String
  deriving FromJson

abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def arr (j : Json) : List Json := (j.getArr?.toOption.map Array.toList).getD []
def strs (xs : List String) : Json := Json.arr (xs.map Json.str).toArray
def nat (n : Nat) : Json := toJson n
def yes : Json := toJson true

/-- M1 M2: a turn that ended with a model request error may continue; a stopped one may
not. The first ending is the request error (any code, Q42a) or the stop. -/
def failed (i : Input) (o : Json) : Bool :=
  match arr (get o "endings") with
  | e :: _ => if i.mode == "stop-first" then e == Json.str "aborted"
      else e != Json.str "aborted" && e != Json.str "completed"
  | [] => false

/-- M1 M3: the accepted continuation is a new turn that logs only an empty retry
message, asks the model once more without repeating the input, and completes; repeating
its request is idempotent. M2: after it completes, or after a stop, a fresh empty prompt
is refused. -/
def outcome (i : Input) (o : Json) : Bool :=
  let stopped := i.mode == "stop-first"
  let errorEnd := (arr (get o "endings")).headD Json.null
  get o "retryAdmitted" == toJson (!stopped) && get o "finalRefused" == yes &&
    get o "endings" == (if stopped then strs ["aborted"] else Json.arr #[errorEnd, Json.str "completed"]) &&
    get o "users" == strs (if stopped then ["user"] else ["user", "retry"]) &&
    get o "requests" == nat (if stopped then 1 else 2) && get o "retryEmpty" == yes && get o "taskOnce" == yes &&
    get o "noToolsOrAutoRetry" == yes

/-- The receipts in order: the prompt; the continuation (refused after a stop); its
repeats, accepted as the same request; and the fresh empty prompt, refused. -/
def receipts (i : Input) (o : Json) : Bool :=
  let got := (arr (get o "frames")).map (get · "receipt") |>.filter (· != Json.null)
  got == (if i.mode == "stop-first" then [yes, toJson false, toJson false] else [yes, yes, yes, yes, toJson false])

def Spec (i : Input) (o : Answer) : Prop := (failed i o && outcome i o && receipts i o) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit42.RetryRules
