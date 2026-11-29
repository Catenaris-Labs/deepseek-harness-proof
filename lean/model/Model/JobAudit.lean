import Model.Identifiers

namespace Model.JobAudit

/-- Project one owner's journal to the two job audit events in sequence order. -/
inductive Event where
  | register (id : JobId)
  | settle (id : JobId)
  deriving DecidableEq

def step (pending : List JobId) : Event → List JobId
  | .register id => if id ∈ pending then pending else pending ++ [id]
  | .settle id => pending.filter (· != id)

/-- After process loss the registry is empty. A writable owner settles all pending IDs. -/
def closers (events : List Event) : List Event :=
  (events.foldl step []).map Event.settle

end Model.JobAudit
