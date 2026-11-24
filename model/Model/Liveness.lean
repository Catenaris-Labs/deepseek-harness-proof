import Model.Session

/-!
Bounded liveness. Each property names an environment event set and a bound:
after the trigger, one event from the set reaches the good state, and later
events cannot leave it. None of them claims that the environment eventually
supplies such an event (a model stream may never return, a user may never
answer); those obligations stay with the environment.
-/

namespace Model.Liveness

/-! ### 1. An accepted prompt is delivered after cold recovery -/

private theorem run_append (m : Smh.Machine σ ε) (xs ys : List ε) :
    m.run (xs ++ ys) = m.runFrom (m.run xs) ys := by
  simp [Smh.Machine.run, Smh.Machine.runFrom, List.foldl_append]

/-- Patched baseline: after any claim-protocol history and one restart, the prompt
    is queued or recorded, and one normal turn (claim, then the durable user
    message) records it. -/
theorem accepted_prompt_delivered (history : List ClaimRecoveryOp) :
    let recovered := (promptJournal true).run (.submit :: history ++ [.restart])
    (recovered = .queued ∨ recovered = .recorded) ∧
    (promptJournal true).runFrom recovered [.claim, .recordUser] = .recorded := by
  have before := repaired_preserves_prompt history
  have h : (promptJournal true).run (.submit :: history ++ [.restart]) =
      (promptJournal true).step ((promptJournal true).run (.submit :: history)) .restart := by
    rw [show (ClaimRecoveryOp.submit :: history ++ [.restart]) = (.submit :: history) ++ [.restart] by simp,
      run_append]
    rfl
  dsimp only
  rw [h]
  rcases before with hq | hc | hr
  · rw [hq]; exact ⟨Or.inl rfl, rfl⟩
  · rw [hc]; exact ⟨Or.inl rfl, rfl⟩
  · rw [hr]; exact ⟨Or.inr rfl, rfl⟩

private theorem lost_absorbs (restore : Bool) (xs : List ClaimRecoveryOp) :
    (promptJournal restore).runFrom .lost xs = .lost := by
  induction xs with
  | nil => rfl
  | cons e es ih => cases e <;> exact ih

/-- Original baseline: a claim interrupted by a restart is never delivered,
    whatever the environment does afterwards, including same-ID retries. -/
theorem original_claim_never_delivered (afterwards : List ClaimRecoveryOp) :
    (promptJournal false).runFrom ((promptJournal false).run [.submit, .claim, .restart]) afterwards = .lost :=
  lost_absorbs false afterwards

/-! ### 2. A pending approval receives a decision -/

/-- A decided approval keeps its owner and decision under every session event. -/
theorem decision_is_final (s : SessionState) (q : ApprovalId) (k : CardOccurrence) (d : ReplyDecision)
    (decided : s.asks q = some ⟨k, some d⟩) (e : SessionOp) :
    (sessionStep s e).asks q = some ⟨k, some d⟩ := by
  cases e with
  | signal j op =>
    cases op <;> simp only [sessionStep, decidePeer] <;> try exact decided
    rename_i peer ev owner allowed
    rw [apply_ite (fun f : ApprovalId → Option ApprovalRecord => f q)]
    by_cases same : q = ev
    · subst same; simp [acceptsSignal, eligiblePeer, decided]
    · simp [putAt, same, decided]
  | ask j a =>
    simp only [sessionStep]
    split
    · by_cases same : q = a <;> simp_all [putAt]
    · exact decided
  | answer a d' => by_cases same : q = a <;> simp_all [sessionStep, putAt]
  | stop j => simp [sessionStep, decided, closeApproval]
  | restart => simp [sessionStep, decided, closeApproval]
  | batch t n cs => simp only [sessionStep, admitSessionBatch]; split <;> exact decided
  | submit p atStep => simp only [sessionStep]; split <;> exact decided
  | _ => simp_all [sessionStep, updateRun, insertRun, dispatchSession] <;> (try split) <;> simp_all

/-- Patched baseline: an answer, a stop of the owning call or a cold restart
    each decides a pending approval in one step. -/
theorem pending_approval_decided (s : SessionState) (q : ApprovalId) (k : CardOccurrence)
    (pending : s.asks q = some ⟨k, none⟩) (e : SessionOp)
    (trigger : (∃ d, e = .answer q d) ∨ e = .stop k ∨ e = .restart) :
    ∃ d, (sessionStep s e).asks q = some ⟨k, some d⟩ := by
  rcases trigger with ⟨d, rfl⟩ | rfl | rfl
  · exact ⟨d, by simp [sessionStep, putAt, pending]⟩
  · exact ⟨.cancelled, by simp [sessionStep, pending, closeApproval]⟩
  · exact ⟨.cancelled, by simp [sessionStep, pending, closeApproval]⟩

/-- Original baseline: cold restart leaves the approval pending. -/
theorem original_restart_leaves_approval_pending (s : SessionState) (q : ApprovalId) (k : CardOccurrence)
    (pending : s.asks q = some ⟨k, none⟩) :
    ((recoveryMachine false).step s .restart).asks q = some ⟨k, none⟩ := by
  rw [original_leaves_ask_open]; exact pending

/-! ### 3. A stopped call reaches a terminal phase with one notice -/

def Terminal : ChildPhase → Prop
  | .aborted | .completed _ => True
  | _ => False

/-- After a stop, the next finish or cold restart ends the call as aborted and
    produces exactly the aborted notice; later events keep it terminal. -/
theorem stopped_call_ends (r : RunSlot) (live : r.phase = .running ∨ r.phase = .stopping)
    (sender : SessionId) (v : String) :
    finishChild v r.stop.phase = .aborted ∧ r.stop.close.phase = .aborted ∧
    childNotice sender (finishChild v r.stop.phase) = some ⟨sender, "aborted", []⟩ := by
  rcases live with h | h <;> simp [RunSlot.stop, RunSlot.close, finishChild, childNotice, h]

theorem terminal_is_final (p : ChildPhase) (terminal : Terminal p) (v : String) :
    finishChild v p = p := by
  cases p <;> simp_all [Terminal, finishChild]

/-! ### 4. A background job reaches a terminal buffer -/

def Settled : Option (Bool × List String) → Prop
  | none => True
  | some (live, _) => live = false

/-- Settlement or cold restart settles the buffer in one step. -/
theorem job_settles (st : Option (Bool × List String)) (e : FollowOp)
    (trigger : e = .finish ∨ e = .crash) : Settled ((followBuffer none).step st e) := by
  rcases trigger with rfl | rfl
  · cases st with
    | none => trivial
    | some p => simp [followBuffer, Settled]
  · trivial

/-- A settled buffer never changes again, so late output after settlement is ignored. -/
theorem settled_job_is_final (st : Option (Bool × List String)) (settled : Settled st)
    (xs : List String) :
    (followBuffer none).runFrom st (xs.map .append ++ [.finish]) = st := by
  have keep : ∀ e : FollowOp, e ≠ .crash → (followBuffer none).step st e = st := by
    intro e notCrash
    cases st with
    | none => cases e <;> simp_all [followBuffer]
    | some p =>
      obtain ⟨live, out⟩ := p
      simp only [Settled] at settled
      subst settled
      cases e <;> simp_all [followBuffer]
  induction xs with
  | nil => exact keep .finish (by simp)
  | cons x rest ih =>
    simp only [List.map_cons, List.cons_append, Smh.Machine.runFrom, List.foldl_cons]
    rw [keep (.append x) (by simp)]
    exact ih

end Model.Liveness
