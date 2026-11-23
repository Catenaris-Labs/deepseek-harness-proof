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

/-- Ordinals distinguish PTC children of the same parent. -/
def sharedRefinement (p : Node) (name : String) : Smh.FnRefinement
    (Model.childId p.callId) (fun n => (descend p n name).callId) where
  input := id
  output := id
  agrees := by
    intro x
    rfl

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

end Unit27
