import Model.Protocols
import Model.Core

namespace Model

/-- Applied when the deployment demands consent at every node of a PTC path.
    Early child replies, duplicate replies and irrelevant keys are all valid inputs. -/
theorem ordered_grants_enable_write [DecidableEq κ] (keys : List κ) :
    (orderedConsent keys).run (keys.map (fun key => .answer key true) ++ [.perform]) = .performed := by
  induction keys with
  | nil => rfl
  | cons k rest ih =>
    simpa [orderedConsent,Smh.Machine.run,Smh.Machine.runFrom] using ih

theorem missing_level_blocks_write [DecidableEq κ] (keys : List κ) (needed : κ)
    (required : needed ∈ keys) (events : List (GateEvent κ))
    (missing : GateEvent.answer needed true ∉ events) :
    (orderedConsent keys).run events ≠ .performed := by
  let safe : ConsentGate κ → Prop
    | .waiting rest => needed ∈ rest
    | .denied => True
    | .performed => False
  have preserve (s : ConsentGate κ) (h : safe s) (es : List (GateEvent κ))
      (absent : GateEvent.answer needed true ∉ es) : safe ((orderedConsent keys).runFrom s es) := by
    induction es generalizing s with
    | nil => exact h
    | cons e tail ih =>
      apply ih
      · cases s with
        | denied => cases e <;> trivial
        | performed => exact False.elim h
        | waiting rest =>
          cases rest with
          | nil => simp [safe] at h
          | cons k ks =>
            cases e with
            | perform => exact h
            | answer name allow =>
              cases allow <;> by_cases same : name = k <;>
                simp_all [safe,orderedConsent]
      · exact fun inside => absent (List.mem_cons_of_mem _ inside)
  have reached := preserve (.waiting keys) required events missing
  intro done
  change safe ((orderedConsent keys).run events) at reached
  rw [done] at reached
  exact reached

end Model
