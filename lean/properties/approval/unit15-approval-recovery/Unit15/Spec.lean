import Unit15.Proofs

/-! The rules of `spec/approval/unit15-approval-recovery.md` as theorems about the model.

`Host` holds each request and each window's event-stream generation; `setGeneration`,
`answer` and `close` are its transitions. The original `2e39e70` and the fork `254a15c`
agree on this unit: its comparison shows no difference and no judge rejection on either. -/

open Lean

namespace Unit15.Spec

/-- R1: a reconnecting window sees every pending request again and no settled one; the
reconnect changes no request. -/
theorem r1_replay (host : Host) (slot : RequestSlot) (window : BrowserWindow) (generation : Nat) :
    get (setGeneration host window (some generation)) slot = get host slot ∧
      ((get host slot).phase = .pending → visible (setGeneration host window (some generation)) slot window) ∧
      (∀ choice, (get host slot).phase = .settled choice → ¬ visible (setGeneration host window (some generation)) slot window) :=
  ⟨recovery_preserves_audit host slot window (some generation), reconnect_replays_pending host slot window generation,
    fun choice settled => reconnect_cannot_replay_settled host slot window generation choice settled⟩

/-- R2: the first valid answer settles the request, which is audited at most once; a
denial runs nothing. -/
theorem r2_first (request : PendingRequest) (winner loser : Choice) (pending : request.phase = .pending) :
    close (close request winner) loser = close request winner ∧ runs (close request .deny) = false :=
  ⟨first_reply_wins request winner loser pending, denied_does_not_execute request pending⟩

theorem r2_once (choices : List Choice) (request : PendingRequest) (valid : consistent request) :
    (choices.foldl close request).audit.length ≤ 1 := arbitrary_replies_settle_at_most_once choices request valid

/-- R3: a repeated answer is inert, an answer from a retired stream changes nothing, and an
answer settles only its own request. -/
theorem r3_late (request : PendingRequest) (choice : Choice) : close (close request choice) choice = close request choice :=
  duplicate_or_lost_receipt_retry_is_inert request choice

theorem r3_stale (host : Host) (slot other : RequestSlot) (window : BrowserWindow) (generation : Nat) (choice : Choice) :
    (host.generation window ≠ some generation → answer host slot window generation choice = host) ∧
      (other ≠ slot → get (answer host slot window generation choice) other = get host other) :=
  ⟨stale_generation_has_no_effect host slot window generation choice,
    reply_cannot_settle_other_approval host slot other window generation choice⟩

end Unit15.Spec
