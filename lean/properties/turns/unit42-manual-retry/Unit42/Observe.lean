import Unit42.Model

/-! The semantic model's prediction of the Web manual-retry observation for one failure
order: the frames of `rpcSteps` along the suite's operations and the trace `judge`
accepts, from the same `settle` and `submit`. -/

open Lean

namespace Unit42

structure ObserveInput where
  mode : String
  deriving FromJson

def observe (i : ObserveInput) : Json := Id.run do
  let stopped := i.mode == "stop-first"
  let code := if i.mode == "timeout" then "TIMEOUT" else "SERVER"
  let phase := if stopped then settle (settle .active .stopped) (.failed code) else settle (settle .active (.failed code)) .stopped
  let (after, accepted) := submit ⟨⟨phase, 1, ["user"]⟩, []⟩ ⟨"retry-id"⟩
  let closed := {after with session.phase := if accepted then RetryPhase.completed else phase}
  let (again, _) := submit closed ⟨"retry-id"⟩
  let failure : List RpcStep := if stopped then [.cancel, .server] else if i.mode == "timeout" then [.timeout] else [.server, .cancel]
  let ops : List RpcStep := [.admitted] ++ failure ++ [.retry] ++
    (if accepted then [.repeatRetry, .complete, .repeatRetry] else []) ++ [.fresh]
  return Json.mkObj [("frames", toJson (rpcSteps ops)),
    ("endings", toJson (if stopped then ["aborted"] else [code, "completed"])), ("users", toJson again.session.users),
    ("requests", toJson again.session.turns), ("retryAdmitted", toJson accepted),
    ("finalRefused", toJson !(submit again ⟨"fresh-id"⟩).2), ("retryEmpty", toJson true), ("taskOnce", toJson true),
    ("noToolsOrAutoRetry", toJson true)]

end Unit42
