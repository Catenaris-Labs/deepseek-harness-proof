import Proofs

namespace HarnessSecurity.AuditQueue

/-- One open, routed JSONL writer. Rows are opaque; equality includes order and
multiplicity. 'ack' means that the awaited persistContiguous call returned. -/
structure State (α : Type) where
  ack : List α := []
  flight : Option (List α) := none
  buffered : List α := []
  deriving Repr

inductive Action (α : Type)
  | publish (row : α)
  | beginWrite
  | persisted
  | writeFailed
  deriving Repr

def pending (s : State α) := s.flight.getD [] ++ s.buffered
def history (s : State α) := s.ack ++ pending s

def step (s : State α) : Action α → State α
  | .publish row => {s with buffered := s.buffered ++ [row]}
  | .beginWrite =>
    if s.flight.isNone && !s.buffered.isEmpty then {s with flight := some s.buffered, buffered := []} else s
  | .persisted =>
    match s.flight with
    | none => s
    | some batch => {s with ack := s.ack ++ batch, flight := none}
  | .writeFailed =>
    match s.flight with
    | none => s
    | some batch => {s with flight := none, buffered := batch ++ s.buffered}

def emitted : Action α → List α
  | .publish row => [row]
  | _ => []

theorem history_step (s : State α) (a : Action α) :
    history (step s a) = history s ++ emitted a := by
  cases s with
  | mk ack flight rows =>
    cases a <;> cases flight <;> cases rows <;>
      simp [history,step,pending,emitted,List.append_assoc]

theorem history_run (s : State α) (ops : List (Action α)) :
    history (ops.foldl step s) = history s ++ ops.flatMap emitted := by
  induction ops generalizing s with
  | nil => simp
  | cons op ops ih => simp [ih,history_step,List.append_assoc]

/-- A completed drain barrier, on a routed writer that has acknowledged each
batch, accounts for every row in the prefix, including publications made
while earlier batches were being written. -/
theorem successful_drain (s : State α) (ops : List (Action α))
    (noFlight : (ops.foldl step s).flight = none)
    (drained : (ops.foldl step s).buffered = []) :
    (ops.foldl step s).ack = history s ++ ops.flatMap emitted := by
  have h := history_run s ops
  simpa [history,pending,noFlight,drained] using h

theorem retry_keeps_order (s : State α) (batch : List α) (busy : s.flight = some batch) :
    (step s .writeFailed).buffered = batch ++ s.buffered ∧
    (step s .writeFailed).ack = s.ack := by simp [step,busy]

theorem publish_ack_unchanged (s : State α) (row : α) :
    (step s (.publish row)).ack = s.ack := rfl

/-- A logged, routed tool start is in the acknowledged prefix after a
covering drain. Publication alone does not advance that prefix. -/
theorem tool_start_after_drain (s : State (String × Nat)) (seq : Nat) (ops : List (Action (String × Nat)))
    (noFlight : (ops.foldl step (step s (.publish (Pure.dshStartTag,seq)))).flight = none)
    (drained : (ops.foldl step (step s (.publish (Pure.dshStartTag,seq)))).buffered = []) :
    ("tool/call",seq) ∈ (ops.foldl step (step s (.publish (Pure.dshStartTag,seq)))).ack := by
  rw [successful_drain _ _ noFlight drained,history_step]
  simp [emitted,Pure.dshStartTag]

end HarnessSecurity.AuditQueue
