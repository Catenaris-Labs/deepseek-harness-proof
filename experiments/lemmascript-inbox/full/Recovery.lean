import «RecoveryProgram.def»
import «inbox.def»

namespace DshRecovery

-- The payload is opaque to recovery; retaining it distinguishes different
-- messages that have the same ID. JSON fixtures use the same full payload.
structure Message where
  id : String
  data : Lean.Json
  deriving Inhabited, Lean.FromJson, Lean.ToJson

inductive Lane | step | turn deriving DecidableEq, Inhabited, Lean.FromJson, Lean.ToJson

structure Entry where
  lane : Lane
  message : Message
  deriving Inhabited

-- A decoded protocol record. Only fields observed by the TS function appear.
structure Event where
  tag : String
  lane : Lane := .step
  start : Int := 0
  count : Int := 0
  inserted : Array Message := #[]
  outcome : Option String := none
  id : String := ""
  fromIndex : Int := 0
  toIndex : Int := 0
  deriving Inhabited, Lean.FromJson, Lean.ToJson

structure State where
  step : List Message := []
  turn : List Message := []
  claims : List Entry := []
  deriving Inhabited

structure Frame where
  state : State
  removed : List Message := []
  moved : Option Message := none

-- ECMAScript splice for integer arguments, including negative/clamped starts.
def splice (xs : List Message) (start count : Int) (ins : Array Message) :=
  let pos := if start < 0 then (Int.ofNat xs.length + start).toNat else min start.toNat xs.length
  let tail := xs.drop pos
  (xs.take pos ++ ins.toList ++ tail.drop count.toNat, tail.take count.toNat)

-- JS Map.set replaces a value in place. Deleting then re-adding appends.
def putClaim (e : Entry) : List Entry → List Entry
  | [] => [e]
  | x :: xs => if x.message.id = e.message.id then e :: xs else x :: putClaim e xs

def eraseClaim (id : String) (xs : List Entry) := xs.filter (fun x => x.message.id != id)

def exec (e : Event) (f : Frame) : RecoveryOp → Option Frame
  | .readSplice => some f  -- decoded Event supplies target, start, count=0, inserted and outcome
  | .spliceQueue =>
    let s := f.state
    let (next, removed) := splice (if e.lane = .step then s.step else s.turn) e.start e.count e.inserted
    let newState := if e.lane = .step then {s with step := next} else {s with turn := next}
    some { f with state := newState, removed }
  | .registerRemoved =>
    let claims := if Pure.recordsClaim e.outcome (e.inserted.map Message.id)
      then f.removed.foldl (fun xs m => putClaim ⟨e.lane,m⟩ xs) f.state.claims else f.state.claims
    some { f with state.claims := claims }
  | .forgetInserted =>
    some { f with state.claims := e.inserted.toList.foldl (fun xs m => eraseClaim m.id xs) f.state.claims }
  | .forgetId => some { f with state.claims := eraseClaim e.id f.state.claims }
  | .clearClaims => some { f with state.claims := [] }
  | .loadMove =>
    let fromIdx := e.fromIndex
    let value := if fromIdx < 0 then none else f.state.turn[fromIdx.toNat]?
    let safe := decide (-(2^53-1 : Int) ≤ fromIdx ∧ fromIdx ≤ 2^53-1)
    if Pure.invalidMove safe value.isSome (value.map Message.id |>.getD "") e.id
        e.toIndex (Int.ofNat f.state.step.length) then none else some { f with moved := value }
  | .removeMove => some { f with state.turn := (splice f.state.turn e.fromIndex 1 #[]).1 }
  | .appendMove => do
    let m ← f.moved
    return { f with state.step := f.state.step ++ [m] }

def step (s : State) (e : Event) : Option State :=
  ( (Pure.eventOps e.tag).toList.foldlM (exec e) {state := s} ).map Frame.state

structure Restore where
  target : String
  start : Nat := 0
  inserted : List Message
  deriving Lean.ToJson, Lean.FromJson

def finish (s : State) : List Restore :=
  Pure.targetOrder.toList.filterMap fun name =>
    let lane := if name = "next-step" then Lane.step else Lane.turn
    let messages := (s.claims.filter (fun x => x.lane == lane)).map Entry.message
    if messages.isEmpty then none else some { target := name, inserted := messages }

def recover (es : List Event) : Option (List Restore) :=
  (es.foldlM step {}).map finish

end DshRecovery
