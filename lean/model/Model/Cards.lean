import Model.Core


namespace Model

/-- Within one session the UI selects an anchor and stores the latest result
    for its key. Both policies process the same declarations and settlements. -/
structure CardOccurrence where
  turn : TurnNumber
  step : Nat
  callId : ToolCallId
  deriving DecidableEq, Lean.FromJson

/-- Fields exposed by the chat row in both the named and cancellation views. -/
structure ToolCardDisplay where
  turn : TurnNumber
  id : ToolCallId
  state : String
  values : List String
  deriving DecidableEq, Lean.FromJson, Lean.ToJson

/-- The three history windows captured while the browser pages backward. -/
structure PagedCardHistory (window : Type) where
  tail : window
  own : Option window
  full : window
  deriving Lean.FromJson

structure LoggedCall where
  seq : JournalSeq
  turn : TurnNumber
  step : Nat
  id : ToolCallId
  name : ToolName
  arg : String
  deriving Lean.FromJson, DecidableEq

structure LoggedToolPayload where
  id : ToolCallId
  failed : ToolResultFailed
  values : List String
  deriving Lean.FromJson, DecidableEq

structure LoggedResult where
  seq : JournalSeq
  turn : TurnNumber
  step : Nat
  sources : List JournalSeq
  payload : LoggedToolPayload
  deriving Lean.FromJson, DecidableEq

/-- A process cut observed before recovery and then after a fresh Host opens the session.
    `calls` contains starts, `before` contains persisted results, and `newEffects`
    is the independent effect log filtered to the new Host. -/
structure ToolCrashObservation where
  calls : List LoggedCall
  before : List LoggedResult
  lastSeq : JournalSeq
  terminal : List TurnEndKind
  newEffects : EffectMarkers
  deriving Lean.FromJson

structure CardSlot (α : Type) where
  anchor : CardOccurrence
  result : Option α

inductive CardUpdate (α : Type) | declare (key : CardOccurrence) | settle (key : CardOccurrence) (value : α)

def cards {κ : Type} (key : CardOccurrence → κ) [DecidableEq κ] (α : Type) :
    Smh.Machine (κ → Option (CardSlot α)) (CardUpdate α) where
  init := fun _ => none
  step slots
    | .declare atCall => putAt slots (key atCall) ((slots (key atCall)).or (some ⟨atCall, none⟩))
    | .settle atCall v => putAt slots (key atCall) ((slots (key atCall)).map fun row => {row with result := some v})

def cardHistory (a b : CardOccurrence) (x y : α) : List (CardUpdate α) :=
  [.declare a, .settle a x, .declare b, .settle b y]

/-- UI rows follow declaration order; a reused raw key has only its first anchor. -/
def visibleRows (queries : List CardOccurrence) (key : CardOccurrence → κ)
    (slots : κ → Option (CardSlot α)) : List (CardOccurrence × α) :=
  queries.filterMap fun c => do
    let row ← slots (key c)
    guard (row.anchor = c)
    return (c, ← row.result)

def CardUpdate.owner : CardUpdate α → CardOccurrence
  | .declare c | .settle c _ => c

end Model
