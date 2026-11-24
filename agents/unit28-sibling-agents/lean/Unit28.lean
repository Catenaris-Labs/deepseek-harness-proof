import Model
import Lean.Data.Json

open Lean
namespace Unit28

attribute [local simp] Model.scopedRows

local instance : FromJson Model.InvocationKey := ⟨Model.decodeInvocationKey "child"⟩

structure ChildCallResult where
  key : Model.InvocationKey
  value : String
  failed : Model.ToolResultFailed
  deriving FromJson, DecidableEq

/-- Pair a tool result with the invocation in its originating child's log. -/
def matching (k : Model.InvocationKey) (log : List ChildCallResult) := Model.scopedRows ChildCallResult.key k log

theorem siblings_have_distinct_keys (a b : Model.SessionId) (callId : Model.ToolCallId) (h : a ≠ b) :
    (Model.InvocationKey.mk a callId) ≠ ⟨b, callId⟩ := fun eq => h (congrArg Model.InvocationKey.sessionId eq)

theorem sibling_result_does_not_change_history (k : Model.InvocationKey) (r : ChildCallResult)
    (h : r.key.sessionId ≠ k.sessionId) (before after : List ChildCallResult) :
    matching k (before ++ r :: after) = matching k (before ++ after) := by
  have hk : r.key ≠ k := fun eq => h (congrArg Model.InvocationKey.sessionId eq)
  simp [matching, List.filter_append, hk]

structure Notice where
  sender : Model.SessionId
  value : String
  deriving FromJson, DecidableEq, ToJson

def notice (r : ChildCallResult) : Notice := ⟨r.key.sessionId, r.value⟩

theorem notice_keeps_sender_after_reordering (a b : ChildCallResult) (h : a.key.sessionId ≠ b.key.sessionId) :
    [notice b, notice a].filter (fun n => decide (n.sender = a.key.sessionId)) = [notice a] := by
  simp [notice, Ne.symm h]

/-- Replay completion events in arrival order. A child reads its own journal;
    its parent is notified of every completion with the original sender. -/
structure Mailbox where
  results : List ChildCallResult := []
  notices : List Notice := []

def receive (s : Mailbox) (r : ChildCallResult) : Mailbox :=
  ⟨s.results ++ [r], s.notices ++ [notice r]⟩

theorem mailbox_replay (s : Mailbox) (events : List ChildCallResult) :
    events.foldl receive s = ⟨s.results ++ events, s.notices ++ events.map notice⟩ := by
  induction events generalizing s with
  | nil => cases s; simp
  | cons r rest ih => simp [ih, receive, List.append_assoc]

theorem replay_routes_to_child (events : List ChildCallResult) (key : Model.InvocationKey) :
    matching key (events.foldl receive {}).results = events.filter (fun r => decide (r.key = key)) := by
  simp [mailbox_replay, matching]

structure Child where
  session : Model.SessionId
  parent : Model.SessionId
  guard : Model.InvocationKey
  body : ChildCallResult
  auditCall : Model.InvocationKey
  auditResult : ChildCallResult
  modelResult : ChildCallResult
  deriving FromJson

inductive Case | bothSuccess | mixed deriving FromJson, DecidableEq
def shared := "unit28-same"
def expected (c : Child) (label : String) (failed : Bool) : ChildCallResult :=
  ⟨⟨c.session, ⟨shared⟩⟩, "VALUE_" ++ label ++ (if failed then "_ERROR" else "_OK"), failed⟩

def childOK (p : Model.SessionId) (c : Child) (r : ChildCallResult) : Prop :=
  c.session ≠ p ∧ c.parent = p ∧ c.guard = r.key ∧ c.auditCall = r.key ∧
  c.body = r ∧ c.auditResult = r ∧ c.modelResult = r
instance (p : Model.SessionId) (c : Child) (r : ChildCallResult) : Decidable (childOK p c r) := by
  unfold childOK; infer_instance

structure SiblingCallObservation where
  parent : Model.SessionId
  a : Child
  b : Child
  entered : List Model.SessionId
  finished : List Model.SessionId
  diskNotices : List Notice
  parentModelNotices : List Notice
  deriving FromJson

def valid (s : Case) (o : SiblingCallObservation) : Bool :=
  let a := expected o.a "ALPHA" false
  let b := expected o.b "BRAVO" (s = .mixed)
  let order := if s = .bothSuccess then [b,a] else [a,b]
  decide (o.a.session ≠ o.b.session ∧ childOK o.parent o.a a ∧ childOK o.parent o.b b ∧
    o.entered = [o.a.session,o.b.session] ∧ o.finished = order.map (·.key.sessionId) ∧
    o.diskNotices = (order.foldl receive {}).notices ∧ o.parentModelNotices = o.diskNotices)

theorem accepted_child_has_one_owner (p : Model.SessionId) (c : Child) (label : String) (failed : Bool)
    (h : childOK p c (expected c label failed)) :
    c.parent = p ∧ c.guard = ⟨c.session, ⟨shared⟩⟩ ∧ c.auditCall = c.guard ∧
    c.auditResult = c.body ∧ c.modelResult = c.auditResult := by
  obtain ⟨_, hp, hg, hc, hb, ha, hm⟩ := h
  exact ⟨hp, hg, hc.trans hg.symm, ha.trans hb.symm, hm.trans ha.symm⟩

theorem accepted_siblings_route_shared_call (s : Case) (o : SiblingCallObservation) (h : valid s o = true) :
    o.a.parent = o.b.parent ∧ o.a.auditCall.callId = o.b.auditCall.callId ∧
    o.a.auditCall.sessionId ≠ o.b.auditCall.sessionId ∧ o.parentModelNotices = o.diskNotices := by
  simp only [valid, decide_eq_true_eq] at h
  obtain ⟨hd, ha, hb, _, _, _, hn⟩ := h
  obtain ⟨_, pa, _, ca, _⟩ := ha
  obtain ⟨_, pb, _, cb, _⟩ := hb
  exact ⟨pa.trans pb.symm, by simp [ca, cb, expected], by simpa [ca, cb, expected] using hd, hn⟩

def judge (s : Case) (o : SiblingCallObservation) : Option String :=
  if valid s o then none else some "sibling identity, result ownership, or parent delivery mismatch"
def predict (s : Case) : List Notice :=
  let a : ChildCallResult := ⟨⟨⟨"ALPHA"⟩, ⟨shared⟩⟩, "VALUE_ALPHA_OK", false⟩
  let failed := s == .mixed
  let b : ChildCallResult := ⟨⟨⟨"BRAVO"⟩, ⟨shared⟩⟩, if failed then "VALUE_BRAVO_ERROR" else "VALUE_BRAVO_OK", failed⟩
  let order := if failed then [a,b] else [b,a]
  (order.foldl receive {}).notices

structure Settlement where
  sender : Model.SessionId
  callId : Model.ToolCallId
  text : String
  failed : Model.ToolResultFailed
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
      let own := notified.filter (fun x => x.sender == ⟨label⟩)
      Json.mkObj [("starts",toJson ["unit28-same"]), ("results",toJson (own.map fun _ => "unit28-same")),
        ("values",toJson (own.map Notice.value))]
    Json.mkObj [("lanes",toJson (["ALPHA","BRAVO"].map lane)), ("notices",toJson notified),
      ("signals",toJson (([] : List String)))]

def siblingMailboxRefinement (k : Model.InvocationKey) : Smh.Refinement
    (⟨{},receive⟩ : Smh.Machine Mailbox ChildCallResult) (Model.historyFeed (α := ChildCallResult) []) where
  state m := matching k m.results
  event r := if r.key = k then some r else none
  init := rfl
  step m r := by by_cases h : r.key = k <;> simp [receive, matching, List.filter_append, Model.historyFeed, h]

/-- The parent's view includes every completion, projected to its actual sender.
    Child-result filtering and parent notification are separate observations. -/
def parentMailboxRefinement : Smh.Refinement
    (⟨{},receive⟩ : Smh.Machine Mailbox ChildCallResult) (Model.historyFeed (α := Notice) []) where
  state := Mailbox.notices
  event r := some (notice r)
  init := rfl
  step _ _ := rfl

def sessionTrace (sid : Model.SessionId) (watched : Model.InvocationKey) : Smh.Refinement Model.observedSession
    (Model.historyFeed (α := ChildCallResult) []) :=
  Model.observeUnit (siblingMailboxRefinement watched) fun
    | .result k failed [value] => some ⟨⟨sid,k.callId⟩,value,failed⟩
    | _ => none

def sessionSlotResult (initial : Model.SessionState) (k : Model.CardOccurrence) (other : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol initial (fun e : Bool × Bool × List String => .result (if e.1 then k else other) e.2.1 e.2.2))
    (⟨(initial.runs k).map Model.RunSlot.result,fun st (value : Model.CardEnd) => st.map (fun r => r.or (some value))⟩ :
      Smh.Machine (Option (Option Model.CardEnd)) _) where
  state s := (s.runs k).map Model.RunSlot.result
  event := fun e => if e.1 || decide (k = other) then some (.returned e.2.1 e.2.2) else none
  init := rfl
  step s e := by
    obtain ⟨pick,f,vs⟩ := e
    cases pick <;> by_cases h : k = other <;> simp [Model.sessionProtocol,Model.sessionStep,Model.updateRun,Model.putAt,h,Option.map_map,Function.comp_def]

theorem sessionSlotResultMixed (initial : Model.SessionState) (k : Model.CardOccurrence) (other : Model.CardOccurrence) :
    Model.directorySlice.Tracks ((sessionSlotResult initial k other).state) :=
  Model.directorySlice.tracks _ (fun _ => rfl)

private def sessionSlotResultDecoder (initial : Model.SessionState) (k : Model.CardOccurrence) (other : Model.CardOccurrence) : Model.DecoderFor (sessionSlotResult initial k other) where
  read
    | .result j f vs => if j = k then some (true,f,vs) else if j = other then some (false,f,vs) else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; obtain ⟨b,f,vs⟩ := x; cases b <;> simp <;> grind

def sessionSlotResultExecution (initial : Model.SessionState) (k : Model.CardOccurrence) (other : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution Model.directorySlice (sessionSlotResult initial k other) (sessionSlotResultDecoder initial k other)) :=
  Model.protocolExecutionProjection Model.directorySlice (sessionSlotResult initial k other) (sessionSlotResultMixed initial k other) (sessionSlotResultDecoder initial k other)

theorem siblingMailboxRefinementInHost (k : Model.InvocationKey) :
    Model.HostSubstitution (siblingMailboxRefinement k) :=
  Model.substituteInHost _

theorem parentMailboxRefinementInHost :
    Model.HostSubstitution (parentMailboxRefinement) :=
  Model.substituteInHost _

theorem sessionSlotResultInHost (initial : Model.SessionState) (k : Model.CardOccurrence) (other : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionSlotResultExecution initial k other)) :=
  Model.replayInHost _

end Unit28
