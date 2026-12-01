import «MoveProgram.types»
import Recovery
import Model.Proofs.SteerRecovery

namespace DshMove
open DshRecovery Model SteerRecovery

private def queued (m : Message) (atStep : Bool) : State :=
  if atStep then {step := [m]} else {turn := [m]}

/-- One already accepted message is pending at index 0. The input specifies
    whether the one journal append has reached the decoded durable prefix. -/
def replay (m : Message) (complete : Bool) : Option State :=
  let move : Event := {tag := Pure.moveTag, id := m.id, fromIndex := 0, toIndex := 0}
  let records := (if complete then [move] else []) ++ [{tag := "turn/end"}]
  records.foldlM step (queued m false)

/-- Keep only the queue of the tracked identity; its arbitrary JSON payload
    is preserved by the scanner while the old model retains its identity. -/
private def encode (m : Message) (p : PromptIdentity) (rows : List PromptRow) : State :=
  {turn := (rows.filter (fun r => r.identity == p && !r.atStep && r.place == .queued)).map (fun _ => m),
   step := (rows.filter (fun r => r.identity == p && r.atStep && r.place == .queued)).map (fun _ => m)}

private theorem move_state (m : Message) (complete : Bool) :
    replay m complete = some (queued m complete) := by
  cases complete <;>
    simp [replay, queued, Pure.moveTag, step, Pure.eventOps, exec, Pure.invalidMove,
          splice, List.foldlM]

private theorem encode_one (m : Message) (p : PromptIdentity) (atStep : Bool) :
    encode m p [⟨p, atStep, .queued⟩] = queued m atStep := by
  cases atStep <;> simp [encode, queued]

theorem atomic (p : PromptIdentity) (payload : Lean.Json) (complete : Bool) :
    let m : Message := ⟨p.messageId.raw, payload⟩
    let initial := sessionStep {} (.submit p false)
    let coldState := (recoveryMachine true).step (applyMoveRecord p complete initial) .restart
    replay m complete = some (encode m p coldState.prompts) := by
  dsimp only
  rw [atomic_move_survives_restart p true complete, encode_one, move_state]

theorem before (p : PromptIdentity) (payload : Lean.Json) :
    let m : Message := ⟨p.messageId.raw, payload⟩
    replay m false = some (encode m p (cold true p .before).prompts) := by
  dsimp only
  rw [before_keeps_next_turn, encode_one, move_state]

theorem inserted (p : PromptIdentity) (payload : Lean.Json) :
    let m : Message := ⟨p.messageId.raw, payload⟩
    replay m true = some (encode m p (cold true p .inserted).prompts) := by
  dsimp only
  rw [inserted_keeps_next_step, encode_one, move_state]

end DshMove
