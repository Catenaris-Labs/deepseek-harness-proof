import Lean.Data.Json

/-! Independent judge for M1–M4 of `spec/turns/unit18-model-stream-retry.md` on the Web
retry observation of `evidence/turns/unit18-model-stream-retry/model-stream-retry.e2e.ts`.
It reads the scenario, the provider plan and the observation and does not use the
semantic model.

Fixture facts: one user prompt; the retry budget is one `TRANSPORT` retry. Each provider
response in the plan is `seed` (a complete batch with call `seed`), `recover` or
`recoverDouble` (call `recovered`; the second repeats the stop frame), `final` (text,
`end_turn`), `drop` (a complete call `unit18-uncommitted-N` and a partial call
`unit18-incomplete-N`, then the connection is cut), `hold` (the same batch, then the
user stops) or `cap` (the same batch, then `max_tokens`). `stopBackoff` stops while a
retry waits. A settled call writes its label to the effects file; a tentative call would
write to a separate file. Checkpoints report the tentative blocks, every provider
request's user copies and history, retries, attempts, calls, results, writes and ends. -/

open Lean

namespace Unit18.StreamRules

structure Input where
  scenario : String
  plan : List String
  deriving FromJson

abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def arr (j : Json) : List Json := (j.getArr?.toOption.map Array.toList).getD []
def strs (xs : List String) : Json := Json.arr (xs.map Json.str).toArray
def nat (n : Nat) : Json := toJson n
def yes : Json := toJson true

def count (p : String → Bool) (xs : List String) : Nat := (xs.filter p).length

/-- The calls whose batch settled successfully, once each, in plan order. -/
def settled (i : Input) : List String :=
  i.plan.filterMap fun m => if m == "seed" then some "seed"
    else if m == "recover" || m == "recoverDouble" then some "recovered" else none

def drops (i : Input) : Nat := count (· == "drop") i.plan
def tentative (i : Input) : Nat := count (fun m => m == "drop" || m == "hold" || m == "cap") i.plan

/-- M1: tentative batches are audited and nothing from them runs or enters history. -/
def m1 (i : Input) (o : Json) : Bool :=
  get o "tentativeBatchesIsolated" == yes && get o "badFileWrites" == nat 0 &&
    get o "observedBatches" == nat (tentative i) && get o "failedAttempts" == nat (drops i) &&
    (arr (get o "steps")).all (fun c => get c "badWrites" == strs [] &&
      (arr (get c "calls")).all (fun id => (settled i).contains (id.getStr?.toOption.getD "")))

/-- M2: a retry repeats only the model request: one user message, settled history only,
completed effects kept, each settled call run once. -/
def m2 (i : Input) (o : Json) : Bool :=
  let calls := settled i
  get o "admittedUsers" == nat 1 && get o "visiblePromptCopies" == nat 1 &&
    get o "calls" == strs calls && get o "results" == strs calls && get o "fileWrites" == strs calls &&
    (arr (get o "requests")).all (fun r => get r "userCopies" == nat 1 &&
      get r "toolsInHistory" == get r "resultsInHistory" &&
      (arr (get r "toolsInHistory")).all (fun id => calls.contains (id.getStr?.toOption.getD ""))) &&
    -- Requests see the settled calls grow, never shrink.
    (let lengths := (arr (get o "requests")).map fun r => (arr (get r "toolsInHistory")).length
     (lengths.zip (lengths.drop 1)).all fun (a, b) => a ≤ b) &&
    (arr (get o "steps")).all (fun c => get c "users" == nat 1 &&
      (arr (get c "requests")).all fun r => get r "userCopies" == nat 1 && get r "tentativeTexts" == nat 0 &&
        get r "tools" == get r "results")

/-- M3: the budget ends retries; a stop during backoff starts none; a stop during a stream
closes it. -/
def m3 (i : Input) (o : Json) : Bool :=
  let scheduled := if i.scenario == "exhausted" then drops i - 1 else drops i
  (arr (get o "retrySteps")).length == scheduled &&
    get o "startedRetries" == nat (if i.scenario == "stopBackoff" then 0 else scheduled) &&
    get o "cancelClosedProvider" == toJson (i.scenario == "stopStream")

/-- M4 and the terminal outcome of each scenario, recorded once and shown. -/
def ending (i : Input) : String :=
  match i.scenario with
  | "exhausted" => "error:TRANSPORT"
  | "stopBackoff" | "stopStream" => "aborted:user"
  | "truncated" => "max-tokens"
  | _ => "completed"

def m4 (i : Input) (o : Json) : Bool :=
  get o "endReason" == Json.str (ending i) && get o "terminalCount" == nat 1 && get o "visibleCorrectTerminal" == yes &&
    (arr (get o "steps")).all (fun c => (arr (get c "ends")).length ≤ 1) &&
    match (arr (get o "steps")).getLast? with
    | some c => get c "ends" == strs [ending i]
    | none => false

def Spec (i : Input) (o : Answer) : Prop := (m1 i o && m2 i o && m3 i o && m4 i o) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit18.StreamRules
