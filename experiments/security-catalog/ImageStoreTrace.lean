import ImageStoreProgram

namespace HarnessSecurity.ImageStoreTrace
open ImageStoreIR ImageStoreProgram

def passed (xs : List Op) : Trace := xs.map (fun op => (op,.ok))

def publication (existing : Bool) : Trace :=
  passed [.home,.stagingDir,.create,.write,.flush,.close,.objectDir] ++
    (if existing then [(.link,.exists),(.hashExisting,.ok)] else [(.link,.ok)]) ++
    passed [.unlinkStage,.protect,.syncShard,.syncObjects]

/-- Compute the entire success language of the pinned control-flow projection.
    Failure traces can contain a successful link or unlink before a later error. -/
theorem complete_success (matchesDigest : Bool) :
    successful (program matchesDigest) =
      (if matchesDigest then [publication false, publication true] else []) := by
  cases matchesDigest <;> decide

theorem success_origin (b : Bool) (t : Trace) (h : (.ok,t) ∈ paths (program b)) :
    b = true ∧ (t = publication false ∨ t = publication true) := by
  have mem := success_mem _ _ h
  rw [complete_success] at mem
  cases b <;> simp_all

end HarnessSecurity.ImageStoreTrace
