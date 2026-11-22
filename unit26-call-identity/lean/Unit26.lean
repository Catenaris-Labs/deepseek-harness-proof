import Lean.Data.Json

open Lean
namespace Unit26

/-- Reference numbers represent JavaScript reference equality within one turn. -/
structure Identity where
  callId : String
  rootCallId : String
  agent : Nat
  session : String
  toolSet : Nat
  token : Nat
  parent : Option Nat
  name : String
  deriving DecidableEq, FromJson

def child (p : Identity) (id name : String) (token : Nat) : Identity :=
  { p with callId := id, name, token, parent := some p.token }

theorem child_lineage (p : Identity) (id name : String) (t : Nat) :
    (child p id name t).parent = some p.token ∧
    (child p id name t).rootCallId = p.rootCallId ∧
    (child p id name t).agent = p.agent ∧ (child p id name t).session = p.session ∧
    (child p id name t).toolSet = p.toolSet := by simp [child]

theorem distinct_siblings (p : Identity) {a b : String} (na nb : String)
    (ta tb : Nat) (h : a ≠ b) : child p a na ta ≠ child p b nb tb :=
  fun eq => h (congrArg Identity.callId eq)

inductive Stage | policy | guard | wrapper | body | result
  deriving DecidableEq, FromJson

structure Visit where
  stage : Stage
  identity : Identity
  deriving DecidableEq, FromJson

/-- The transport body is observed indirectly through its child dispatches. -/
def stages (allowed probeBody : Bool) : List Stage :=
  [.policy, .guard] ++ (if allowed then [.wrapper] ++ (if probeBody then [.body] else []) else []) ++ [.result]

def trace (i : Identity) (allowed probeBody : Bool) : List Visit :=
  (stages allowed probeBody).map (fun s => ⟨s, i⟩)

theorem observed_identity (i : Identity) (allowed probe : Bool) {v : Visit}
    (h : v ∈ trace i allowed probe) : v.identity = i := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  rfl

theorem denied_has_no_body (i : Identity) (probe : Bool) (v : Visit)
    (h : v ∈ trace i false probe) : v.stage ≠ .body := by
  simp [trace, stages] at h
  rcases h with h | h | h <;> subst v <;> intro contra <;> cases contra

/-- Persisted start/result keys. Only PTC child events store explicit lineage. -/
structure Key where
  session : String
  callId : String
  root : Option String
  parent : Option String
  deriving DecidableEq, FromJson

def key (i : Identity) (parentId : Option String) : Key :=
  ⟨i.session, i.callId, parentId.map (fun _ => i.rootCallId), parentId⟩

theorem child_audit (p : Identity) (id name : String) (t : Nat) :
    key (child p id name t) (some p.callId) =
      ⟨p.session, id, some p.rootCallId, some p.callId⟩ := rfl

structure Row where
  visits : List Visit
  started : Key
  settled : Key
  failed : Bool
  deriving FromJson

inductive Mode | native | ptc deriving FromJson
structure Output where
  session : String
  rows : List Row
  deriving FromJson

def checkRow (r : Row) (i : Identity) (parentId : Option String) (allowed probe : Bool) : Bool :=
  decide (r.visits = trace i allowed probe ∧ r.started = key i parentId ∧
    r.settled = r.started ∧ r.failed = !allowed)

theorem accepted_row_binds_execution_and_audit (r : Row) (i : Identity)
    (p : Option String) (allowed probe : Bool) (h : checkRow r i p allowed probe = true) :
    (∀ v ∈ r.visits, v.identity = i) ∧ r.started = key i p ∧ r.settled = key i p := by
  simp only [checkRow, decide_eq_true_eq] at h
  exact ⟨fun _ hv => observed_identity i allowed probe (h.1 ▸ hv), h.2.1, h.2.2.1.trans h.2.1⟩

def root (ref : Identity) (session id name : String) (token : Nat) : Identity :=
  ⟨id, id, ref.agent, session, ref.toolSet, token, none, name⟩

def accepts (mode : Mode) (o : Output) : Bool := Id.run do
  let some first := o.rows.head? | return false
  let some v := first.visits.head? | return false
  let ref := v.identity
  if ref.agent == 0 || ref.toolSet == 0 || o.session.isEmpty then return false
  let tokens := o.rows.filterMap (fun r => r.visits.head?.map (·.identity.token))
  if tokens.contains 0 || tokens.eraseDups != tokens then return false
  match mode, o.rows, tokens with
  | .native, [a,b], [ta,tb] =>
    return checkRow a (root ref o.session "unit26-a" "probe_allowed" ta) none true true &&
      checkRow b (root ref o.session "unit26-b" "probe_denied" tb) none false true
  | .ptc, [p,a,b], [tp,ta,tb] =>
    let r := root ref o.session "unit26-root" "run_code" tp
    return checkRow p r none true false &&
      checkRow a (child r "unit26-root:ptc:1" "probe_allowed" ta) (some r.callId) true true &&
      checkRow b (child r "unit26-root:ptc:2" "probe_denied" tb) (some r.callId) false true
  | _, _, _ => return false

def judge (mode : Mode) (o : Output) : Option String :=
  if accepts mode o then none else some "policy, body, result or durable identity differs from the call tree"
end Unit26
