import Lean.Data.Json

/-! Independent judge for H1–H3 of `spec/gate/unit37-hook-identity.md` on the Web
approval observation of `evidence/gate/unit37-hook-identity/hook-identity.e2e.ts`. It
reads the case and the observation and does not use the semantic model.

Fixture facts: the model calls `unit37_marker` once; the policy hook asks for approval
and the browser allows or denies it. The execution wrapper replaces the signal, or in the
`cached` case returns a result itself without calling the body; the post-execute hook
passes the result on. With `protect`, the fixture locks the call's ID, Agent and tool set
and tries to overwrite them at the policy (and, if allowed, at the wrapper). The
observation reports the stages seen in order; whether every stage saw one call, Session,
Agent and tool set; whether the approval, declaration, start, request and result name
that call; whether the decision answers that request and the result cites the start; the
journal order; the outcome; and at which stages all overwrite attempts were rejected. -/

open Lean

namespace Unit37.HookRules

structure Input where
  choice : String
  protect : Bool
  cached : Bool
  deriving FromJson

abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def yes : Json := toJson true
def strs (xs : List String) : Json := Json.arr (xs.map Json.str).toArray

/-- H1: one call identity through every stage and every durable record. -/
def h1 (o : Json) : Bool :=
  get o "sameIdentity" == yes && get o "agentPresent" == yes && get o "approvalMatches" == yes &&
    get o "durableCalls" == toJson [true, true, true, true] && get o "requestMatches" == yes &&
    get o "sourcedAtStart" == yes && get o "ordered" == yes

/-- H2: a refused call skips guard, wrapper and body; post-processing and the result run. -/
def h2 (i : Input) (o : Json) : Bool :=
  get o "stages" == strs (if i.choice == "allow" then
    (if i.cached then ["policy", "guard", "wrapper", "post", "result"]
     else ["policy", "guard", "wrapper", "body", "post", "result"])
    else ["policy", "post", "result"])

/-- H3: replacing the signal or the result changes neither the identity nor the outcome
the decision allows; an attempt to overwrite a locked identity field is refused. -/
def h3 (i : Input) (o : Json) : Bool :=
  let grant := i.choice == "allow"
  get o "outcome" == Json.str (if grant then "allowed-once" else "rejected") &&
    get o "failed" == toJson (!grant) && get o "bodyResult" == toJson grant &&
    get o "challenges" == strs (if !i.protect then [] else if grant then ["policy", "wrapper"] else ["policy"])

def Spec (i : Input) (o : Answer) : Prop := (h1 o && h2 i o && h3 i o) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit37.HookRules
