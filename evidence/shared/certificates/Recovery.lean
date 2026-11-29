import Unit21
namespace RecoveryCertificate
inductive Cut | queued | claimed | recorded
inductive Restarts | one (a : Bool) | two (a b : Bool) | three (a b c : Bool) | four (a b c d : Bool)
def Restarts.retries : Restarts → List Bool
  | .one a => [a] | .two a b => [a,b] | .three a b c => [a,b,c] | .four a b c d => [a,b,c,d]
def schedule (cut : Cut) (rs : Restarts) : List Model.ClaimRecoveryOp :=
  let head := match cut with
    | .queued => [.submit] | .claimed => [.submit,.claim] | .recorded => [.submit,.claim,.recordUser]
  head ++ rs.retries.flatMap (fun retry => if retry then [.submit,.restart] else [.restart]) ++ [.submit]
-- IDs in queue/user rows must roundtrip to the observed first submission.
-- The probe independently allocates that identity in each baseline and schedule.
abbrev Identity := String × String
abbrev Frame := Option Bool × Option Nat × List Identity × List Identity × List Identity
abbrev Observation := Identity × List Frame
def expected (patched atStep : Bool) (cut : Cut) (rs : Restarts) (seed : Identity) : List Frame :=
  let m := Model.promptJournal patched
  m.replay (fun s e =>
    let next := m.step s e
    let receipt : Option Bool × Option Nat := match e with
      | .submit => (some true,some (if s = .unseen then 1 else 0)) | _ => (none,none)
    (receipt.1,receipt.2,if next = .queued && atStep then [seed] else [],
      if next = .queued && !atStep then [seed] else [],if next = .recorded then [seed] else []))
    (schedule cut rs)

/-- Schedules the claimed-prompt fix is meant to change: a restart after the claim, before `user/message`. -/
def trigger : Cut → Bool | .claimed => true | _ => false

/-- Regression frame: outside the trigger the two journals produce the same frames for every probe identity. -/
theorem frame : ∀ (atStep : Bool) (cut : Cut) (rs : Restarts) (seed : Identity),
    trigger cut = false → expected true atStep cut rs seed = expected false atStep cut rs seed := by
  intro atStep cut rs seed h
  cases cut
  · rcases rs with a | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c, d⟩ <;> cases atStep <;>
      (try cases a) <;> (try cases b) <;> (try cases c) <;> (try cases d) <;> rfl
  · simp [trigger] at h
  · rcases rs with a | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c, d⟩ <;> cases atStep <;>
      (try cases a) <;> (try cases b) <;> (try cases c) <;> (try cases d) <;> rfl

set_option synthInstance.maxSize 1024 in
/-- The trigger is tight: on every triggering schedule the fix changes the frames. -/
theorem trigger_changes : ∀ (atStep : Bool) (cut : Cut) (rs : Restarts),
    trigger cut = true → expected true atStep cut rs ("","") ≠ expected false atStep cut rs ("","") := by
  intro atStep cut rs h
  cases cut
  · simp [trigger] at h
  · rcases rs with a | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c, d⟩ <;> cases atStep <;>
      (try cases a) <;> (try cases b) <;> (try cases c) <;> (try cases d) <;> decide
  · simp [trigger] at h
end RecoveryCertificate
