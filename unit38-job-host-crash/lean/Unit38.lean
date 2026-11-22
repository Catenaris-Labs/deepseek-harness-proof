import Lean.Data.Json
open Lean
namespace Unit38

structure History where
  id : String
  owner : String
  settlement : Option String
  saved : List String
  noticeOutput : List String
  deriving DecidableEq, FromJson

structure State where
  history : History
  live : Bool
  ring : List String
  runs : Nat
  deriving DecidableEq

/-- The local backend loses its registry and ring. Recovery serves the committed journal. -/
def restart (s : State) : State := { s with live := false, ring := [] }

/-- A follow operation requires a live record even when history contains its ID. -/
def retained (id : String) (s : State) : Option (List String) :=
  if s.live && s.history.id == id then some s.ring else none

theorem cold_follow_has_no_ring (id : String) (s : State) :
    retained id (restart s) = none := by simp [retained, restart]
theorem histories_survive_different_live_tails (a b : State)
    (journal : a.history = b.history) (effects : a.runs = b.runs) :
    restart a = restart b := by
  cases a; cases b; simp_all [restart]

theorem keeps_registration_and_evidence (s : State) : (restart s).history = s.history := rfl
theorem missing_settlement_stays_incomplete (s : State) (h : s.history.settlement = none) :
    (restart s).history.settlement = none := h
theorem terminal_survives (s : State) (v : String) (h : s.history.settlement = some v) :
    (restart s).history.settlement = some v := h
theorem registry_and_ring_lost (s : State) : (restart s).live = false ∧ (restart s).ring = [] := ⟨rfl,rfl⟩
theorem no_replay (s : State) : (restart s).runs = s.runs := rfl
theorem restart_twice (s : State) : restart (restart s) = restart s := rfl

structure Cold where
  history : History
  listed : Bool
  followMissing : Bool
  killMissing : Bool
  deriving FromJson
structure Trace where
  id : String
  owner : String
  disk : History
  afterStop : String
  liveStatus : String
  liveOutput : List String
  cold : List Cold
  originalRuns : Nat
  laterRuns : Nat
  deriving FromJson

def judge (mode : String) (o : Trace) : Option String := Id.run do
  if !["running","completed","killed","completed-large"].contains mode then return some "unknown scenario"
  let status := if mode == "completed-large" then "completed" else mode
  let terminal := if status == "running" then none else some status
  let notice := if mode == "completed" || mode == "killed" then ["ring"] else []
  let expected : History := ⟨o.id, o.owner, terminal, ["read"], notice⟩
  if o.id.isEmpty || o.owner.isEmpty || o.disk != expected then return some "wrong durable boundary"
  if o.afterStop != "running" || o.liveStatus != status || o.liveOutput != ["read","ring"] then
    return some "wrong precrash job"
  if o.originalRuns != 1 || o.laterRuns != 0 then return some "producer replayed"
  let recovered := restart ⟨o.disk,true,o.liveOutput,o.originalRuns⟩
  if o.cold.length != 2 then return some "missing reboot"
  for c in o.cold do
    if c.history != recovered.history then return some "wrong cold history"
    if c.listed != recovered.live || c.followMissing != (retained o.id recovered).isNone || !c.killMissing then return some "stale live job"
  return none
end Unit38
