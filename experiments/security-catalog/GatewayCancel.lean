import GatewayApply
import «GatewayCancelProgram.types»

namespace HarnessSecurity.GatewayCancel
open Pure

structure Config where
  carrier : Option Nat
  control : Nat
  peer : Nat
  uplink : Bool
  stream : Bool

inductive Signal where
  | direct (carrier : Option Nat)
  | joined (sources : List Nat)
  deriving DecidableEq

def select (c : Config) :=
  if gcDirect c.uplink c.stream then Signal.direct c.carrier else
    let base := (gcJoinBase c.carrier.isNone (c.carrier.getD 0) c.control).toList.map Int.toNat
    .joined (base ++ (if gcAddPeer c.stream then [c.peer] else []))

def Signal.sources : Signal → List Nat
  | .direct c => c.toList
  | .joined ids => ids

def Signal.token (never fresh : Nat) : Signal → Nat
  | .direct none => never
  | .direct (some k) => k
  | .joined _ => fresh

theorem direct_iff (c : Config) (carrier : Option Nat) :
    select c = .direct carrier ↔ c.uplink = false ∧ c.stream = false ∧ c.carrier = carrier := by
  cases c with
  | mk req ctrl peer uplink stream =>
    cases uplink <;> cases stream <;> simp [select,gcDirect]

theorem participants_iff (c : Config) (id : Nat) :
    id ∈ (select c).sources ↔ c.carrier = some id ∨
      ((c.uplink = true ∨ c.stream = true) ∧ id = c.control) ∨ (c.stream = true ∧ id = c.peer) := by
  cases c with
  | mk req ctrl peer uplink stream =>
    cases req with
    | none => cases uplink <;> cases stream <;> simp [select,gcDirect,gcJoinBase,gcAddPeer,Signal.sources]
    | some k =>
      by_cases same : k = ctrl <;> cases uplink <;> cases stream <;>
        simp_all [select,gcDirect,gcJoinBase,gcAddPeer,Signal.sources] <;> grind

structure Notice (ρ : Type) where
  source : Nat
  reason : ρ

/-- Sources may already be aborted when the method signal is constructed.
    After construction, the first contributing abort event fixes the reason. -/
def initial (s : Signal) (state : Nat → Option ρ) := s.sources.findSome? state

def reason (s : Signal) (prior : Option ρ) (notices : List (Notice ρ)) :=
  prior.orElse fun _ => (notices.find? (fun n => s.sources.contains n.source)).map Notice.reason

theorem reason_sticky (s : Signal) (r : ρ) (ns : List (Notice ρ)) :
    reason s (some r) ns = some r := rfl

theorem reason_projection (s : Signal) (prior : Option ρ) (ns : List (Notice ρ)) :
    reason s prior ns = reason s prior (ns.filter (fun n => s.sources.contains n.source)) := by
  unfold reason
  rw [List.find?_filter]
  simp

def withSignal (h : GatewayApply.Host) (config : GatewayApply.Request → Config)
    (never : Nat) (fresh : GatewayApply.Request → Nat) : GatewayApply.Host :=
  {h with signal := fun r mode => (select {config r with stream := mode}).token never (fresh r)}

theorem prepared_signal (h : GatewayApply.Host) (config : GatewayApply.Request → Config)
    (never : Nat) (fresh : GatewayApply.Request → Nat) (s : GatewayApply.Selection) (p : GatewayApply.Prepared)
    (ok : GatewayApply.prepare (withSignal h config never fresh) s = some p) :
    p.signal = (select {config s.request with stream := s.definition.stream}).token never (fresh s.request) ∧
      (s.definition.cancellation = true → p.args[s.definition.schema.params.length]? = some (.signal p.signal)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := (GatewayApply.prepare_iff ..).1 ok
  exact ⟨rfl,(GatewayApply.applied_arguments _ _ _ ok).2.2.2.2.2⟩

inductive Winner (α : Type)
  | next (done : Bool) (a : α)
  | failed
  | abort

structure Poll (ρ α : Type) where
  before : List (Notice ρ)
  during : List (Notice ρ)
  winner : Winner α

inductive Effect (α : Type)
  | pull
  | item (value : α)
  | unlink
  | closeUplink
  | returnIterator
  deriving DecidableEq

structure Cleanup where
  uplinkClosed : Bool
  hasReturn : Bool

def cleanup (c : Cleanup) : List (Effect α) :=
  [.unlink,.closeUplink] ++ (if c.uplinkClosed && c.hasReturn then [.returnIterator] else [])

inductive Demand (ρ α : Type)
  | poll (window : Poll ρ α)
  | stop

/-- A finite observation starting at the generator loop. The caller can
    stop a suspended generator. A pending race exposes its actual winner. -/
def run (s : Signal) (c : Cleanup) (prior : Option ρ) : List (Demand ρ α) → List (Effect α)
  | [] => []
  | .stop :: _ => cleanup c
  | .poll w :: rest =>
    let atPoll := reason s prior w.before
    if gcStop atPoll.isSome then cleanup c else
      .pull :: (match w.winner with
        | .next done a => if gcDone done then cleanup c else
            .item a :: run s c (reason s atPoll w.during) rest
        | .failed | .abort => cleanup c)

theorem no_new_pull (s : Signal) (c : Cleanup) (r : ρ) (ds : List (Demand ρ α)) :
    run s c (some r) ds = if ds.isEmpty then [] else cleanup c := by
  cases ds with
  | nil => rfl
  | cons d ds => cases d <;> rfl

theorem abort_before_poll (s : Signal) (c : Cleanup) (p : Option ρ) (w : Poll ρ α) (ds : List (Demand ρ α))
    (cancelled : (reason s p w.before).isSome = true) :
    run s c p (.poll w :: ds) = cleanup c := by simp [run,cancelled,gcStop]

theorem value_wins_during_abort (s : Signal) (c : Cleanup) (p : Option ρ) (w : Poll ρ α)
    (a : α) (ds : List (Demand ρ α)) (openAtPoll : reason s p w.before = none)
    (won : w.winner = .next false a) (aborted : (reason s none w.during).isSome = true) :
    run s c p (.poll w :: ds) = [.pull,.item a] ++ (if ds.isEmpty then [] else cleanup c) := by
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp aborted
  simp [run,openAtPoll,won,hr,gcStop,gcDone,no_new_pull]

theorem abort_wins_race (s : Signal) (c : Cleanup) (p : Option ρ) (w : Poll ρ α)
    (ds : List (Demand ρ α)) (openAtPoll : reason s p w.before = none) (won : w.winner = .abort) :
    run s c p (.poll w :: ds) = .pull :: cleanup c := by simp [run,openAtPoll,won,gcStop]

def restrict (s : Signal) : Demand ρ α → Demand ρ α
  | .stop => .stop
  | .poll w => .poll {w with before := w.before.filter (fun n => s.sources.contains n.source),
                             during := w.during.filter (fun n => s.sources.contains n.source)}

theorem unrelated_signals_invisible (s : Signal) (c : Cleanup) (ds : List (Demand ρ α)) (prior : Option ρ) :
    run s c prior ds = run s c prior (ds.map (restrict s)) := by
  induction ds generalizing prior with
  | nil => rfl
  | cons d ds ih =>
    cases d with
    | stop => rfl
    | poll w =>
      simp only [List.map_cons,restrict,run]
      rw [← reason_projection s prior w.before]
      split <;> try rfl
      cases w.winner with
      | next done a =>
        rw [← reason_projection s _ w.during,ih]
      | failed | abort => rfl

theorem initial_agrees (s : Signal) (left right : Nat → Option ρ)
    (same : ∀ id ∈ s.sources, left id = right id) : initial s left = initial s right := by
  unfold initial
  generalize he : s.sources = ids at same ⊢
  clear he
  induction ids with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.findSome?_cons]
    rw [same k (by simp)]
    cases right k with
    | some _ => rfl
    | none => exact ih (fun id mem => same id (List.mem_cons_of_mem _ mem))

theorem reason_present (s : Signal) (p : Option ρ) (ns : List (Notice ρ)) :
    (reason s p ns).isSome = true ↔ p.isSome = true ∨ ∃ n ∈ ns, n.source ∈ s.sources := by
  cases p with
  | some r => simp [reason]
  | none =>
    simp [reason,List.find?_isSome]

/-- Specialize the actual method-entry theorem to the stream's Peer signal.
    Once a poll observes its disposal (including any earlier latched reason),
    no underlying next is started at that poll or any later poll. -/
theorem peer_disposal_at_poll (reg : DescriptorRegistry.State GatewayApply.Definition)
    (src : String → Option GatewayApply.Definition) (t : HttpRouting.Tables) (x : HttpRouting.Access)
    (r : GatewayApply.Request) (h : GatewayApply.Host) (cfg : GatewayApply.Request → Config)
    (never : Nat) (fresh : GatewayApply.Request → Nat) (p : GatewayApply.Prepared)
    (body : GatewayApply.invocation reg src t x r (withSignal h cfg never fresh) true = some p)
    (clean : Cleanup) (prior : Option ρ) (w : Poll ρ α) (ds : List (Demand ρ α))
    (disposed : ∃ n ∈ w.before, n.source = (cfg r).peer) :
    let signal := select {cfg r with stream := true}
    p.signal = signal.token never (fresh r) ∧ run signal clean prior (.poll w :: ds) = cleanup clean := by
  obtain ⟨sel,admitted,ready,mode⟩ := (GatewayApply.invocation_iff ..).1 body
  obtain ⟨_,d,vals,_,_,_,rfl⟩ := (GatewayApply.admit_iff ..).1 admitted
  obtain ⟨_,_,_,_,_,args,v,m,_,_,_,eq⟩ := (GatewayApply.prepare_iff ..).1 ready
  have stream : d.stream = true := by simpa [eq,GatewayApply.packet] using mode.symm
  refine ⟨?_,?_⟩
  · simpa [stream] using (prepared_signal _ _ _ _ _ _ ready).1
  · apply abort_before_poll
    apply (reason_present ..).2
    obtain ⟨n,member,id⟩ := disposed
    exact Or.inr ⟨n,member,(participants_iff ..).2 (Or.inr (Or.inr ⟨rfl,id⟩))⟩

end HarnessSecurity.GatewayCancel
