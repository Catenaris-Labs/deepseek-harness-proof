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
end RecoveryCertificate
