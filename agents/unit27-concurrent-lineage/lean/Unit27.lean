import Model
import Lean.Data.Json

open Lean
namespace Unit27

structure Delivery where
  session : Model.SessionId
  callId : Model.ToolCallId
  payload : String
  deriving FromJson, DecidableEq

def inbox (sid : Model.SessionId) (events : List Delivery) : List Delivery :=
  events.filter (fun e => decide (e.session = sid))

theorem other_session_invisible (sid : Model.SessionId) (e : Delivery) (h : e.session ≠ sid)
    (before after : List Delivery) :
    inbox sid (before ++ e :: after) = inbox sid (before ++ after) := by
  simp [inbox, List.filter_append, h]

theorem reverse_completion_isolated (a b : Delivery) (h : a.session ≠ b.session) :
    inbox a.session [b,a] = [a] ∧ inbox b.session [b,a] = [b] := by
  simp [inbox, h, Ne.symm h]

structure Node where
  name : Model.ToolName
  callId : Model.ToolCallId
  parent : Option Model.ToolCallId
  root : Model.ToolCallId
  deriving FromJson, DecidableEq, ToJson

def descend (p : Node) (ordinal : Nat) (name : String) : Node :=
  ⟨name, Model.childId p.callId ordinal, some p.callId, p.root⟩

def chain (p : Node) : List (Nat × String) → List Node
  | [] => []
  | (n,name) :: rest => let c := descend p n name; c :: chain c rest

theorem each_edge_has_immediate_parent (p : Node) (n : Nat) (name : String) :
    (descend p n name).parent = some p.callId := rfl

theorem all_descendants_keep_root (p : Node) (path : List (Nat × String)) :
    ∀ x ∈ chain p path, x.root = p.root := by
  induction path generalizing p with
  | nil => simp [chain]
  | cons head rest ih =>
    obtain ⟨n, name⟩ := head
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · subst x; rfl
    · exact ih (descend p n name) x h

def linked (p : Node) : List Node → Prop
  | [] => True
  | c :: rest => c.parent = some p.callId ∧ c.root = p.root ∧ linked c rest

theorem chain_links_every_level (p : Node) (path : List (Nat × String)) :
    linked p (chain p path) := by
  induction path generalizing p with
  | nil => trivial
  | cons head rest ih =>
    obtain ⟨n, name⟩ := head
    exact ⟨rfl, rfl, ih (descend p n name)⟩

theorem configured_chain_depth (p : Node) (path : List (Nat × String)) :
    (chain p path).length = path.length := by
  induction path generalizing p with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨n, name⟩ := head
    simp [chain, ih]

inductive CompositionMode | native | standardPtc | composed | deeper deriving FromJson
def rootId := "unit27-shared"
def tree (m : CompositionMode) : List Node :=
  let p : Node := ⟨"run_code", ⟨rootId⟩, none, ⟨rootId⟩⟩
  match m with
  | .native => [{ p with name := "probe_leaf" }]
  | .standardPtc => p :: chain p [(1, "probe_leaf")]
  | .composed => p :: chain p [(1, "outer_program"), (1, "inner_program"), (1, "probe_leaf")]
  | .deeper => p :: chain p [(1, "outer_program"), (1, "middle_program"), (1, "inner_program"), (1, "probe_leaf")]

structure Lane where
  session : Model.SessionId
  agent : Nat
  toolSet : Nat
  starts : List Node
  finishes : List Node
  body : Delivery
  model : Delivery
  disk : Delivery
  deriving FromJson

structure ConcurrentCallObservation where
  a : Lane
  b : Lane
  entered : List Model.SessionId
  completed : List Model.SessionId
  deriving FromJson

def laneMatches (m : CompositionMode) (l : Lane) (payload : String) : Bool :=
  let nodes := tree m
  let leafId := (nodes.getLast?.map Node.callId).getD ⟨""⟩
  decide (l.starts = nodes ∧ l.finishes = nodes.reverse ∧
    l.body = ⟨l.session, leafId, payload⟩ ∧
    l.model = ⟨l.session, ⟨rootId⟩, payload⟩ ∧ l.disk = l.model)

def valid (m : CompositionMode) (o : ConcurrentCallObservation) : Bool :=
  decide (o.a.session ≠ o.b.session ∧ o.a.agent ≠ o.b.agent ∧ o.a.toolSet ≠ o.b.toolSet ∧
    o.a.agent > 0 ∧ o.b.agent > 0 ∧ o.a.toolSet > 0 ∧ o.b.toolSet > 0 ∧
    o.entered = [o.a.session, o.b.session] ∧ o.completed = [o.b.session, o.a.session]) &&
    laneMatches m o.a "RESULT_ALPHA" && laneMatches m o.b "RESULT_BRAVO"

theorem accepted_lane_delivers_own_result (m : CompositionMode) (l : Lane) (v : String)
    (h : laneMatches m l v = true) :
    l.disk = ⟨l.session, ⟨rootId⟩, v⟩ ∧ l.model = l.disk := by
  simp only [laneMatches, decide_eq_true_eq] at h
  exact ⟨h.2.2.2.2.trans h.2.2.2.1, h.2.2.2.2.symm⟩

theorem accepted_run_separates_shared_id_results (m : CompositionMode) (o : ConcurrentCallObservation)
    (h : valid m o = true) :
    o.a.disk.callId = o.b.disk.callId ∧
    inbox o.a.session [o.b.disk, o.a.disk] = [o.a.model] ∧
    inbox o.b.session [o.b.disk, o.a.disk] = [o.b.model] := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  have ha := accepted_lane_delivers_own_result m o.a "RESULT_ALPHA" h.1.2
  have hb := accepted_lane_delivers_own_result m o.b "RESULT_BRAVO" h.2
  have hs := h.1.1.1
  rw [ha.2, hb.2, ha.1, hb.1]
  simp [inbox, hs, Ne.symm hs]

def judge (mode : CompositionMode) (o : ConcurrentCallObservation) : Option String :=
  if valid mode o then none else some "cross-session result, invalid lineage, or missing overlap"
def predict (mode : CompositionMode) := tree mode

def laneSteps (m : CompositionMode) : List Json :=
  let lineage := tree m
  let lane := fun (done_ : Bool) => Json.mkObj [("starts",toJson lineage),
    ("finishes",toJson (if done_ then lineage.reverse else []))]
  [[lane false], [lane false,lane false], [lane false,lane true], [lane true,lane true]].map toJson

/-- Forget the turn/step and all but the immediate parent when reading the PTC journal. -/
def asNode (p : Model.PtcCursor) : Node :=
  ⟨p.name, p.current.callId, p.ancestors.head?.map (·.callId), p.root⟩

def pathMachine (p : Node) : Smh.Machine Node (Nat × String) :=
  ⟨p, fun n e => descend n e.1 e.2⟩

def pathRefinement (initial : Model.PtcCursor) : Smh.Refinement
    (Model.ptcMachine initial) (pathMachine (asNode initial)) where
  state := asNode
  event e := some (e.ordinal,e.name)
  init := rfl
  step _ _ := rfl

theorem journal_at_arbitrary_depth (p : Model.PtcCursor) (path : List Model.PtcEdge) :
    asNode ((Model.ptcMachine p).run path) =
      (pathMachine (asNode p)).run (path.map fun e => (e.ordinal,e.name)) := by
  simpa [pathRefinement] using (pathRefinement p).run path

def deliveryRefinement (sid : Model.SessionId) : Smh.Refinement
    (Model.historyFeed (α := Delivery) []) (Model.historyFeed (α := Delivery) []) where
  state := inbox sid
  event d := if d.session = sid then some d else none
  init := rfl
  step xs d := by by_cases same : d.session = sid <;> simp [inbox,Model.historyFeed,List.filter_append,same]

theorem session_path_root (s out : Model.SessionState) (p : Model.PtcCursor) (path : List Model.PtcEdge)
    (r : Model.RunSlot) (seen : s.runs p.current = some r) (root : r.root = p.root)
    (parent : r.parent = p.ancestors.head?) (ok : Model.spawnPath s p path = some out) :
    let leaf := (Model.ptcMachine p).run path
    ∃ slot, out.runs leaf.current = some slot ∧ slot.root = (asNode leaf).root := by
  obtain ⟨slot,h,_,hr⟩ := Model.spawned_path_preserves_lineage _ _ _ _ seen root parent _ ok
  exact ⟨slot,h,hr.trans (Model.ptc_root_and_depth p path).1.symm⟩

/-- Watch the PTC cursor of one entered path; siblings with another parent
    have their own trace. The allocation theorem below requires freshness. -/
theorem session_path_parent (s out : Model.SessionState) (p : Model.PtcCursor) (path : List Model.PtcEdge)
    (r : Model.RunSlot) (seen : s.runs p.current = some r) (root : r.root = p.root)
    (parent : r.parent = p.ancestors.head?) (ok : Model.spawnPath s p path = some out) :
    let leaf := (Model.ptcMachine p).run path
    ∃ slot, out.runs leaf.current = some slot ∧ slot.parent.map Model.CardOccurrence.callId = (asNode leaf).parent := by
  obtain ⟨slot,h,hp,_⟩ := Model.spawned_path_preserves_lineage _ _ _ _ seen root parent _ ok
  exact ⟨slot,h,congrArg (Option.map Model.CardOccurrence.callId) hp⟩

def enteredTokens (k : Model.CardOccurrence) (root : Model.ToolCallId) (token : Nat) : Smh.Refinement Model.observedSession
    (Model.tokenLineage (root,none,token)) :=
  Model.observeSession _ (Model.onSurface k fun
    | .ptcEnter _ _ next => some next
    | _ => none)

def sessionParents (k : Model.CardOccurrence) (id root : Model.ToolCallId) (name : String) (parent : Option Nat) (token : Nat) : Smh.Refinement
    (Model.inFlightProtocol k {} (fun next => .ptcEnter id name next))
    (Model.tokenLineage (root,parent,token)) :=
  Model.tokenProjection k id root name parent token

/-- Latest observed nested entry of a live occurrence. The first entry
    inherits its parent token from the boundary; later entries use the previous
    token. The root ID is read from the declared slot. -/
def lastNestedEntry (k : Model.CardOccurrence) (boundary : Nat) (s : Model.SessionState) :
    Option (Model.ToolCallId × Nat × Nat) := do
  let slot ← s.runs k
  guard (Model.liveOccurrence s k)
  let current :: prior := (s.surfaces k).tokens | none
  return (slot.root,prior.head?.getD boundary,current)

theorem last_entry_after_mixed_events (s : Model.SessionState) (k : Model.CardOccurrence)
    (boundary : Nat) (events : List Model.SessionOp) :
    let final := Model.sessionMachine.runFrom s events
    let entries := (Model.sessionMachine.replayFrom (Model.tokenChange k) s events).foldl Model.applyToken
      (s.surfaces k).tokens
    lastNestedEntry k boundary final = (do
      let slot ← final.runs k
      guard (Model.liveOccurrence final k)
      let current :: prior := entries | none
      return (slot.root,prior.head?.getD boundary,current)) := by
  simp only [lastNestedEntry, Model.tokens_after_trace]

theorem stopped_entry_absent_after_reuse (host : Model.SessionId → Model.SessionState)
    (sid : Model.SessionId) (k : Model.CardOccurrence) (r : Model.RunSlot)
    (declared : (host sid).runs k = some r) (boundary : Nat) (suffix : List Model.RoutedOp) :
    lastNestedEntry k boundary ((Model.hostJournal.runFrom host (⟨sid,.stop k⟩ :: suffix)) sid) = none := by
  have closed : Model.ClosedOccurrence ((Model.hostJournal.step host ⟨sid,.stop k⟩) sid) k := by
    simpa [Model.hostJournal,Model.putAt] using Model.stopped_declared_slot _ _ _ declared
  obtain ⟨row,seen,phase⟩ := Model.closed_after_suffix _ sid k closed suffix
  change (Model.hostJournal.runFrom host (⟨sid,.stop k⟩ :: suffix) sid).runs k = some row at seen
  simp [lastNestedEntry,Model.liveOccurrence,seen,phase,guard]

theorem sessionParentsMixed (k : Model.CardOccurrence) (id root : Model.ToolCallId) (name : String) (parent : Option Nat) (token : Nat) :
    (Model.surfaceSlice k).Tracks (Model.whenLive k (sessionParents k id root name parent token).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

private def sessionParentsDecoder (k : Model.CardOccurrence) (id root : Model.ToolCallId) (name : String) (parent : Option Nat) (token : Nat) : Model.LiveDecoderFor (sessionParents k id root name parent token) where
  read
    | .signal j (.ptcEnter c nm v) => if j = k ∧ c = id ∧ nm = name then some v else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; simp

def sessionParentsExecution (k : Model.CardOccurrence) (id root : Model.ToolCallId) (name : String) (parent : Option Nat) (token : Nat) : Smh.Refinement Model.sessionMachine
    (Model.liveExecution k (Model.surfaceSlice k) (sessionParents k id root name parent token) (sessionParentsDecoder k id root name parent token)) :=
  Model.liveExecutionProjection k (Model.surfaceSlice k) (sessionParents k id root name parent token) (sessionParentsMixed k id root name parent token) (sessionParentsDecoder k id root name parent token)

theorem pathRefinementInHost (initial : Model.PtcCursor) :
    Model.HostSubstitution (pathRefinement initial) :=
  Model.substituteInHost _

theorem deliveryRefinementInHost (sid : Model.SessionId) :
    Model.HostSubstitution (deliveryRefinement sid) :=
  Model.substituteInHost _

theorem sessionParentsInHost (k : Model.CardOccurrence) (id root : Model.ToolCallId) (name : String) (parent : Option Nat) (token : Nat) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionParentsExecution k id root name parent token)) :=
  Model.replayInHost _

end Unit27
