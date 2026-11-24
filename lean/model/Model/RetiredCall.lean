import Model.Session


namespace Model

/-- A declared occurrence never re-enters running after it has stopped. This
    invariant does not require an approval request to have existed. -/
def ClosedOccurrence (s : SessionState) (k : CardOccurrence) :=
  ∃ r, s.runs k = some r ∧ r.phase ≠ .running

end Model
