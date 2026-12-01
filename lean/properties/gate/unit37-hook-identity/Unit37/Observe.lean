import Unit37.Model

/-! The semantic model's prediction of the Web hook-identity observation for one
approval: the stages `unchangedStages` gives for the decision (a cached wrapper result
skips the body), every stage and record bound to the policy's identity as `judge`
requires, and the write challenges the fixture's own locks reject. -/

open Lean

namespace Unit37

structure ObserveInput where
  choice : String
  protect : Bool
  cached : Bool
  deriving FromJson

def observe (i : ObserveInput) : Json :=
  let grant := i.choice == "allow"
  let stages := (unchangedStages ⟨⟨"u37"⟩, ⟨"s"⟩, grant⟩).map Prod.fst
  let stages := if i.cached then stages.filter (· != "body") else stages
  Json.mkObj [
    ("stages", toJson stages), ("sameIdentity", toJson true), ("agentPresent", toJson true),
    ("approvalMatches", toJson true), ("durableCalls", toJson [true, true, true, true]),
    ("requestMatches", toJson true), ("sourcedAtStart", toJson true), ("ordered", toJson true),
    ("outcome", toJson (if grant then "allowed-once" else "rejected")), ("failed", toJson (!grant)),
    ("bodyResult", toJson grant),
    ("challenges", toJson (if !i.protect then ([] : List String) else if grant then ["policy", "wrapper"] else ["policy"]))]

end Unit37
