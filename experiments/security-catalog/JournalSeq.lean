import Proofs

namespace HarnessSecurity.JournalSeq

/-- The constructor checks every supplied sequence before admitting the seed.
Other constructor validations can still reject a seed accepted by this guard. -/
def seedOK : Nat → List Nat → Bool
  | _, [] => true
  | i, s :: ss => !Pure.journalRejectSeed s i && seedOK (i+1) ss

theorem seed_consecutive (i : Nat) (ss : List Nat) :
    seedOK i ss = true ↔ ss = List.range' i ss.length := by
  induction ss generalizing i with
  | nil => simp [seedOK]
  | cons s ss ih => simp [seedOK, Pure.journalRejectSeed, List.range', ih]

inductive Write where
  | single | plugin | batch (size : Nat) | noCommit
  deriving Repr

def assigned (length : Nat) : Write → List Nat
  | .single | .plugin => [(Pure.journalSingleSeq length).toNat]
  | .batch size => (List.range size).map fun (i : Nat) => (Pure.journalBatchSeq length i).toNat
  | .noCommit => []

def run (log : List Nat) : List Write → List Nat
  | [] => log
  | w :: ws => run (log ++ assigned log.length w) ws

private theorem batch_num (n i : Nat) : (Pure.journalBatchSeq n i).toNat = n + i := by
  rfl

private theorem extends_range (n : Nat) (w : Write) :
    List.range n ++ assigned n w = List.range (n + (assigned n w).length) := by
  cases w with
  | single | plugin => simp [assigned,Pure.journalSingleSeq,List.range_succ]
  | noCommit => simp [assigned]
  | batch k =>
    simpa [assigned,batch_num] using (List.range_add (n:=n) (m:=k)).symm

private theorem run_range (n : Nat) (ws : List Write) :
    run (List.range n) ws = List.range (run (List.range n) ws).length := by
  induction ws generalizing n with
  | nil => simp [run]
  | cons w ws ih =>
    simp only [run,List.length_range,extends_range]
    apply ih

theorem history_consecutive (seed : List Nat) (accepted : seedOK 0 seed = true) (ws : List Write) :
    run seed ws = List.range (run seed ws).length := by
  have h := (seed_consecutive 0 seed).mp accepted
  rw [← List.range_eq_range'] at h
  simpa only [← h] using run_range seed.length ws

/-- Compare the result reference to the sequence of the first tool/call and
the next tool/call after any finite number of committed intervening events. -/
theorem distinct_start_references (before between : Nat) :
    Pure.dshResultSources (Pure.journalSingleSeq before) ≠
      Pure.dshResultSources (Pure.journalSingleSeq (before + 1 + between)) := by
  simp [Pure.dshResultSources,Pure.journalSingleSeq]
  omega

private theorem retains_prefix (log : List Nat) (ws : List Write) :
    ∃ tail, run log ws = log ++ tail := by
  induction ws generalizing log with
  | nil => exact ⟨[], by simp [run]⟩
  | cons w ws ih =>
    obtain ⟨tail,ht⟩ := ih (log ++ assigned log.length w)
    exact ⟨assigned log.length w ++ tail, by simpa only [run,List.append_assoc] using ht⟩

theorem restored_reference (seed : List Nat) (valid : seedOK 0 seed = true) (ws : List Write)
    (i : Nat) (inSeed : i < seed.length) :
    (run seed ws)[i]? = some i ∧ Pure.dshResultSources (Pure.journalSingleSeq i) = #[(i : Int)] := by
  obtain ⟨tail,h⟩ := retains_prefix seed ws
  obtain sorted := (seed_consecutive 0 seed).mp valid
  rw [← List.range_eq_range'] at sorted
  constructor
  · rw [h,List.getElem?_append_left inSeed]
    conv_lhs => rw [sorted]
    simp [inSeed]
  · rfl

end HarnessSecurity.JournalSeq
