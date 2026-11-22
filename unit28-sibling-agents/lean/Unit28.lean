import Lean.Data.Json

open Lean
namespace Unit28

structure Key where
  child : String
  callId : String
  deriving FromJson, DecidableEq

structure Result where
  key : Key
  value : String
  failed : Bool
  deriving FromJson, DecidableEq

/-- Pair a tool result with the invocation in its originating child's log. -/
def matching (k : Key) (log : List Result) := log.filter (fun r => decide (r.key = k))

theorem siblings_have_distinct_keys (a b callId : String) (h : a ≠ b) :
    (Key.mk a callId) ≠ ⟨b, callId⟩ := fun eq => h (congrArg Key.child eq)

theorem sibling_result_does_not_change_history (k : Key) (r : Result)
    (h : r.key.child ≠ k.child) (before after : List Result) :
    matching k (before ++ r :: after) = matching k (before ++ after) := by
  have hk : r.key ≠ k := fun eq => h (congrArg Key.child eq)
  simp [matching, List.filter_append, hk]

structure Notice where
  sender : String
  value : String
  deriving FromJson, DecidableEq

def notice (r : Result) : Notice := ⟨r.key.child, r.value⟩

theorem notice_keeps_sender_after_reordering (a b : Result) (h : a.key.child ≠ b.key.child) :
    [notice b, notice a].filter (fun n => decide (n.sender = a.key.child)) = [notice a] := by
  simp [notice, Ne.symm h]

structure Child where
  session : String
  parent : String
  guard : Key
  body : Result
  auditCall : Key
  auditResult : Result
  modelResult : Result
  deriving FromJson

inductive Case | bothSuccess | mixed deriving FromJson, DecidableEq
def shared := "unit28-same"
def expected (c : Child) (label : String) (failed : Bool) : Result :=
  ⟨⟨c.session, shared⟩, "VALUE_" ++ label ++ (if failed then "_ERROR" else "_OK"), failed⟩

def childOK (p : String) (c : Child) (r : Result) : Prop :=
  c.session ≠ p ∧ c.parent = p ∧ c.guard = r.key ∧ c.auditCall = r.key ∧
  c.body = r ∧ c.auditResult = r ∧ c.modelResult = r
instance (p : String) (c : Child) (r : Result) : Decidable (childOK p c r) := by
  unfold childOK; infer_instance

structure Observation where
  parent : String
  a : Child
  b : Child
  entered : List String
  finished : List String
  diskNotices : List Notice
  parentModelNotices : List Notice
  deriving FromJson

def valid (s : Case) (o : Observation) : Bool :=
  let a := expected o.a "ALPHA" false
  let b := expected o.b "BRAVO" (s = .mixed)
  let order := if s = .bothSuccess then [b,a] else [a,b]
  decide (o.a.session ≠ o.b.session ∧ childOK o.parent o.a a ∧ childOK o.parent o.b b ∧
    o.entered = [o.a.session,o.b.session] ∧ o.finished = order.map (·.key.child) ∧
    o.diskNotices = order.map notice ∧ o.parentModelNotices = o.diskNotices)

theorem accepted_child_has_one_owner (p : String) (c : Child) (label : String) (failed : Bool)
    (h : childOK p c (expected c label failed)) :
    c.parent = p ∧ c.guard = ⟨c.session, shared⟩ ∧ c.auditCall = c.guard ∧
    c.auditResult = c.body ∧ c.modelResult = c.auditResult := by
  obtain ⟨_, hp, hg, hc, hb, ha, hm⟩ := h
  exact ⟨hp, hg, hc.trans hg.symm, ha.trans hb.symm, hm.trans ha.symm⟩

theorem accepted_siblings_route_shared_call (s : Case) (o : Observation) (h : valid s o = true) :
    o.a.parent = o.b.parent ∧ o.a.auditCall.callId = o.b.auditCall.callId ∧
    o.a.auditCall.child ≠ o.b.auditCall.child ∧ o.parentModelNotices = o.diskNotices := by
  simp only [valid, decide_eq_true_eq] at h
  obtain ⟨hd, ha, hb, _, _, _, hn⟩ := h
  obtain ⟨_, pa, _, ca, _⟩ := ha
  obtain ⟨_, pb, _, cb, _⟩ := hb
  exact ⟨pa.trans pb.symm, by simp [ca, cb, expected], by simpa [ca, cb, expected] using hd, hn⟩

def judge (s : Case) (o : Observation) : Option String :=
  if valid s o then none else some "sibling identity, result ownership, or parent delivery mismatch"
end Unit28
