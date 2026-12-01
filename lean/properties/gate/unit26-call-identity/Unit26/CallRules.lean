import Lean.Data.Json

/-! Independent judge for I3 of `spec/gate/unit26-call-identity.md` on the Web identity
observation of `evidence/gate/unit26-call-identity/call-identity.e2e.ts`. It reads the
mode and the observation and does not use the semantic model.

Fixture facts: one model response calls `probe_allowed` (`unit26-a`) and `probe_denied`
(`unit26-b`) natively, or one `run_code` (`unit26-root`) whose program calls them as
`unit26-root:ptc:1` and `unit26-root:ptc:2`. A guard refuses `probe_denied`. Every
policy hook, guard, execution wrapper, body and result hook records the call's identity;
each row also carries the durable start and settlement keys. The `run_code` body
itself is not instrumented. Runtime handles (Agent,
tool set, call token, parent token) are numbered by first appearance, `0` for absence;
the Session is `submitted` when it is the one the prompt went to. -/

open Lean

namespace Unit26.CallRules

structure Input where
  mode : String
  deriving FromJson

abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def arr (j : Json) : List Json := (j.getArr?.toOption.map Array.toList).getD []
def str (s : String) : Json := Json.str s

structure Call where
  id : String
  name : String
  parent : Option String
  allowed : Bool

def calls (i : Input) : List Call :=
  if i.mode == "ptc" then
    [⟨"unit26-root", "run_code", none, true⟩, ⟨"unit26-root:ptc:1", "probe_allowed", some "unit26-root", true⟩,
     ⟨"unit26-root:ptc:2", "probe_denied", some "unit26-root", false⟩]
  else [⟨"unit26-a", "probe_allowed", none, true⟩, ⟨"unit26-b", "probe_denied", none, false⟩]

def stages (row : Json) : List String := (arr (get row "visits")).map fun v => (get v "stage").getStr?.toOption.getD ""

def tokenOf (row : Json) : Json := match arr (get row "visits") with
  | v :: _ => get (get v "identity") "token" | [] => Json.null

/-- I3: every hook, guard, wrapper, body and result of one call sees that call and one
Session, Agent, tool set and call token; its durable start and settlement carry the same
call, root and parent. -/
def rowOk (i : Input) (rows : List Json) (c : Call) (row : Json) : Bool :=
  let key := Json.mkObj [("session", str "submitted"), ("callId", str c.id),
    ("root", match c.parent with | some p => str p | none => Json.null),
    ("parent", match c.parent with | some p => str p | none => Json.null)]
  let first := match arr (get row "visits") with | v :: _ => get v "identity" | [] => Json.null
  let parentToken := match c.parent with
    | some p => (rows.zip (calls i)).findSome? (fun (r, d) => if d.id == p then some (tokenOf r) else none)
    | none => none
  get row "started" == key && get row "settled" == key && get row "failed" == toJson (!c.allowed) &&
    -- A refused call never reaches its wrapper or body; `run_code`'s own body is not instrumented.
    stages row == (if !c.allowed then ["policy", "guard", "result"]
      else if c.name == "run_code" then ["policy", "guard", "wrapper", "result"]
      else ["policy", "guard", "wrapper", "body", "result"]) &&
    (arr (get row "visits")).all (fun v =>
      let id := get v "identity"
      get id "callId" == str c.id && get id "name" == str c.name && get id "session" == str "submitted" &&
        get id "rootCallId" == str (c.parent.getD c.id) && get id "agent" == get first "agent" &&
        get id "toolSet" == get first "toolSet" && get id "token" == get first "token" &&
        get id "token" != toJson (0 : Nat) &&
        get id "parent" == (match parentToken with | some t => t | none => Json.null))

def Spec (i : Input) (o : Answer) : Prop :=
  (let rows := arr (get o "rows")
   rows.length == (calls i).length && ((calls i).zip rows).all (fun (c, r) => rowOk i rows c r) &&
     -- Distinct calls have distinct tokens.
     (let tokens := rows.map tokenOf
      tokens.eraseDups.length == tokens.length)) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit26.CallRules
