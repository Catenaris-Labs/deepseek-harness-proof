import Lean.Data.Json

/-! Independent judge for D1–D4 of `spec/turns/unit46-stop-crash-redelivery.md` on the Web
observation of `evidence/turns/unit46-stop-crash-redelivery/stop-crash-redelivery.e2e.ts`.
It reads the interleaving and the observation and does not use the semantic model.

Fixture facts: the model asks for one call `u39-old` whose body writes its ID once and
then waits; `settled` releases it after the stop, before the crash. Hosts are reported
as `first`, `second`, `third`. -/

open Lean

namespace Unit46.Rules

structure Input where
  mode : String
  deriving FromJson

abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def arr (j : Json) : List Json := (j.getArr?.toOption.map Array.toList).getD []
def strs (xs : List String) : Json := Json.arr (xs.map Json.str).toArray
def nat (n : Nat) : Json := toJson n
def yes : Json := toJson true

def Spec (i : Input) (o : Answer) : Prop :=
  let settled := i.mode == "settled"
  let code := if settled then "ABORTED" else "TOOL_OUTCOME_UNKNOWN"
  let ending := if settled then "aborted" else "interrupted"
  let frames := arr (get o "frames")
  let crashed := frames.dropWhile (get · "op" != Json.str "crash")
  -- D1: every delivery is accepted, one user message, the original; one model request.
  ((arr (get o "receipts")).length == 5 && (arr (get o "receipts")).all (· == Json.mkObj [("accepted", yes)]) &&
    frames.all (fun f => get f "users" == nat 1 && get f "sameMessage" == yes && get f "requests" == nat 1 &&
      get f "calls" == strs ["u39-old"] && get f "effects" == strs ["u39-old"]) &&
    get o "modelRequests" == nat 1 &&
    -- D2: before the stop settles anything, nothing is recorded, connected or not.
    (frames.takeWhile (get · "op" != Json.str "stop") ++ (frames.filter (get · "op" == Json.str "stop"))).all
      (fun f => get f "codes" == strs [] && get f "ends" == strs []) &&
    -- D3: the drained stop is aborted; a stop cut by the crash recovers as unknown and interrupted.
    (!settled || (frames.find? (get · "op" == Json.str "drain")).map (fun f => get f "codes" == strs ["ABORTED"] &&
      get f "ends" == strs ["aborted"]) == some true) &&
    !crashed.isEmpty && crashed.all (fun f => get f "codes" == strs [code] && get f "ends" == strs [ending]) &&
    get o "results" == Json.arr #[Json.mkObj [("sameCall", yes), ("linked", yes), ("code", Json.str code)]] &&
    get o "calls" == nat 1 &&
    -- D4: both cold starts keep the old prefix and users; the body ran once, in the first Host.
    (arr (get o "reopened")).length == 2 &&
    (arr (get o "reopened")).all (fun r => get r "prefixKept" == yes && get r "sameUsers" == yes &&
      get r "users" == nat 1 && get r "code" == Json.str code && get r "ends" == strs [ending]) &&
    get o "effects" == Json.arr #[Json.arr #[Json.str "first", Json.str "u39-old"]] &&
    get o "providerErrors" == Json.arr #[]) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit46.Rules
