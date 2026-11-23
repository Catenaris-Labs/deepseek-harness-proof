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
  deriving FromJson, DecidableEq, ToJson

def notice (r : Result) : Notice := ⟨r.key.child, r.value⟩

theorem notice_keeps_sender_after_reordering (a b : Result) (h : a.key.child ≠ b.key.child) :
    [notice b, notice a].filter (fun n => decide (n.sender = a.key.child)) = [notice a] := by
  simp [notice, Ne.symm h]

/-- Replay completion events in arrival order. A child reads its own journal;
    its parent is notified of every completion with the original sender. -/
structure Mailbox where
  results : List Result := []
  notices : List Notice := []

def receive (s : Mailbox) (r : Result) : Mailbox :=
  ⟨s.results ++ [r], s.notices ++ [notice r]⟩

theorem mailbox_replay (s : Mailbox) (events : List Result) :
    events.foldl receive s = ⟨s.results ++ events, s.notices ++ events.map notice⟩ := by
  induction events generalizing s with
  | nil => cases s; simp
  | cons r rest ih => simp [ih, receive, List.append_assoc]

theorem replay_routes_to_child (events : List Result) (key : Key) :
    matching key (events.foldl receive {}).results = events.filter (fun r => decide (r.key = key)) := by
  simp [mailbox_replay, matching]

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
    o.diskNotices = (order.foldl receive {}).notices ∧ o.parentModelNotices = o.diskNotices)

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
def predict (s : Case) : List Notice :=
  let a : Result := ⟨⟨"ALPHA", shared⟩, "VALUE_ALPHA_OK", false⟩
  let failed := s == .mixed
  let b : Result := ⟨⟨"BRAVO", shared⟩, if failed then "VALUE_BRAVO_ERROR" else "VALUE_BRAVO_OK", failed⟩
  let order := if failed then [a,b] else [b,a]
  (order.foldl receive {}).notices

structure Settlement where
  sender : String
  callId : String
  text : String
  failed : Bool
  deriving FromJson

/-- Results may share a call ID. Each notification retains its sender after
    folding the completions in arrival order. -/
def noticesAfter (events : List Settlement) : List (List Notice) := go {} events
where
  go (box : Mailbox) : List Settlement → List (List Notice)
    | [] => []
    | e :: rest =>
      let next := receive box ⟨⟨e.sender,e.callId⟩,e.text,e.failed⟩
      next.notices :: go next rest

def laneSteps (s : Case) : List Json :=
  let order := predict s
  ([(0,false),(1,false),(2,false)] : List (Nat × Bool)).map fun (n, _) =>
    let notified := order.take n
    let lane := fun (label : String) =>
      let own := notified.filter (fun x => x.sender == label)
      Json.mkObj [("starts",toJson ["unit28-same"]), ("results",toJson (own.map fun _ => "unit28-same")),
        ("values",toJson (own.map Notice.value))]
    Json.mkObj [("lanes",toJson (["ALPHA","BRAVO"].map lane)), ("notices",toJson notified),
      ("signals",toJson (([] : List String)))]

end Unit28
