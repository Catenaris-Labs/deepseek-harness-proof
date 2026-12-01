import Recovery
import Model.Proofs.Recovery
import Model.Proofs.Liveness

namespace DshRecovery.PromptBridge
open Model

/-- One request, in the ordinary lane. The controller's receipt and the
    conversation's durable admission are observations supplied by this driver. -/
structure View where
  inbox : State := {}
  seen : Bool := false
  recorded : Bool := false

def enqueue (m : Message) : Event :=
  {tag := "agent/inbox/spliced", lane := .turn, inserted := #[m]}

def restoreEvent (r : Restore) : Event :=
  {tag := "agent/inbox/spliced", lane := if r.target = "next-step" then .step else .turn,
   start := r.start, inserted := r.inserted.toArray}

/-- Encode protocol requests as committed events. Restart actually computes
    and replays the scanner's repair rows before closing the turn. -/
def advanceWith (restore : Bool) (m : Message) (v : View) (op : ClaimRecoveryOp) : Option View := do
  match op with
  | .submit =>
    if v.seen then return v
    return {v with inbox := ← step v.inbox (enqueue m), seen := true}
  | .claim =>
    if v.inbox.turn.isEmpty then return v
    let event : Event := {tag := "agent/inbox/spliced", lane := .turn, count := 1,
                          outcome := Pure.journalOutcome false 1}
    return {v with inbox := ← step v.inbox event}
  | .recordUser =>
    if v.inbox.claims.isEmpty then return v
    return {v with inbox := ← step v.inbox {tag := "user/message", id := m.id}, recorded := true}
  | .restart =>
    let rows := if restore then finish v.inbox else []
    let events := rows.map restoreEvent ++ [{tag := "turn/end"}]
    return {v with inbox := ← events.foldlM step v.inbox}

abbrev advance := advanceWith true

def embed (m : Message) : PromptLocation → View
  | .unseen => {}
  | .queued => {seen := true, inbox.turn := [m]}
  | .claimed => {seen := true, inbox.claims := [⟨.turn, m⟩]}
  | .recorded => {seen := true, recorded := true}
  | .lost | .steering => {seen := true}

def allowed (p : PromptLocation) := p ≠ .steering

private theorem one_event (restore : Bool) (m : Message) (p : PromptLocation) (op : ClaimRecoveryOp)
    (h : allowed p) :
    advanceWith restore m (embed m p) op = some (embed m ((promptJournal restore).step p op)) ∧
      allowed ((promptJournal restore).step p op) := by
  cases restore <;> cases p <;> cases op <;>
    simp_all [allowed, advanceWith, embed, promptJournal, enqueue, restoreEvent, step,
      Pure.eventOps, Pure.journalOutcome, Pure.recordsClaim, Pure.targetOrder,
      exec, splice, finish, putClaim, eraseClaim, List.foldlM]

theorem replayWith (restore : Bool) (m : Message) (p : PromptLocation) (h : allowed p) (ops : List ClaimRecoveryOp) :
    ops.foldlM (advanceWith restore m) (embed m p) = some (embed m ((promptJournal restore).runFrom p ops)) := by
  induction ops generalizing p with
  | nil => rfl
  | cons op rest ih =>
    obtain ⟨agrees, next⟩ := one_event restore m p op h
    simpa [List.foldlM_cons, agrees, Smh.Machine.runFrom] using ih _ next

/-- Transfer the catalog theorem to the scanned queues and the recorded bit. -/
theorem accepted_survives (m : Message) (suffix : List ClaimRecoveryOp) :
    ∃ v, (.submit :: suffix).foldlM (advance m) {} = some v ∧
      (v.inbox.turn = [m] ∨ v.inbox.claims.map Entry.message = [m] ∨ v.recorded = true) := by
  refine ⟨_, replayWith true m .unseen (by simp [allowed]) (.submit :: suffix), ?_⟩
  rcases Model.repaired_preserves_prompt suffix with h | h | h <;>
    change (promptJournal true).runFrom .unseen (.submit :: suffix) = _ at h <;>
    rw [h] <;> simp [embed]

/-- The bound is the same as in the old theorem: after restart the driver is
    given one claim and one durable admission. The schedule is an input. -/
theorem delivered_after_normal_turn (m : Message) (history : List ClaimRecoveryOp) :
    ∃ v, (ClaimRecoveryOp.submit :: history ++ [ClaimRecoveryOp.restart]).foldlM (advance m) {} = some v ∧
      (v.inbox.turn = [m] ∨ v.recorded = true) ∧
      ∃ w, [ClaimRecoveryOp.claim, .recordUser].foldlM (advance m) v = some w ∧ w.recorded = true := by
  let ops := ClaimRecoveryOp.submit :: history ++ [.restart]
  let p := (promptJournal true).runFrom .unseen ops
  obtain ⟨ready, delivery⟩ := Model.Liveness.accepted_prompt_delivered history
  change p = .queued ∨ p = .recorded at ready
  change (promptJournal true).runFrom p [.claim, .recordUser] = .recorded at delivery
  have hp : allowed p := by rcases ready with h | h <;> simp [h, allowed]
  refine ⟨embed m p, replayWith true m .unseen (by simp [allowed]) ops, ?_, _, replayWith true m p hp _, ?_⟩
  · rcases ready with h | h <;> simp [h, embed]
  · rw [delivery]
    rfl

#print axioms accepted_survives
#print axioms delivered_after_normal_turn
end DshRecovery.PromptBridge
