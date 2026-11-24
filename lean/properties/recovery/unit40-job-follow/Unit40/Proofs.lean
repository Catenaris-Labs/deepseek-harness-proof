import Unit40.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit40

attribute [local simp] Model.byteWindow

theorem retained (c e : Nat) (h : e ≤ c) : start c e = c ∧ lost c e = false := by
  simp [start, lost, Nat.max_eq_left h, Nat.not_lt_of_ge h]

theorem evicted (c e : Nat) (h : c < e) : start c e = e ∧ lost c e = true := by
  simp [start, lost, Nat.max_eq_right (Nat.le_of_lt h), h]

theorem resume_remaining (c e endPos : Nat) (h : start c e ≤ endPos) :
    start c e + (endPos - start c e) = endPos := by omega

theorem eof (p e : Nat) (h : e ≤ p) : start p e = p ∧ p - start p e = 0 := by
  simp [(retained p e h).1]

theorem trimmed_end_is_original_end (xs : List String) (base budget : Nat) :
    (trim budget base xs).1 + ((trim budget base xs).2.map String.utf8ByteSize).sum =
      base + (xs.map String.utf8ByteSize).sum := by
  induction xs generalizing base with
  | nil => simp [trim]
  | cons x xs ih =>
    simp only [trim]; split
    · rfl
    · rw [ih]; simp [Nat.add_assoc]

theorem read_after_eviction_returns_retained_suffix (xs : List String) (cursor base : Nat)
    (evicted : cursor ≤ base) : readChunks cursor base xs = xs := by
  cases xs <;> simp [readChunks, evicted]

end Unit40

namespace Unit40

theorem reconnect_gap_iff (c e : Nat) : lost c e = true ↔ c < e := by simp [lost, Model.byteWindow]

def ringEndRefinement (budget : Nat) : Smh.Refinement
    (⟨(0,[]),writeRing budget⟩ : Smh.Machine (Nat × List String) String) Model.byteCursor where
  state s := s.1 + (s.2.map String.utf8ByteSize).sum
  event chunk := some chunk.utf8ByteSize
  init := rfl
  step s x := by
    simpa [writeRing, Model.byteCursor, List.map_append, List.sum_append, Nat.add_assoc] using
      trimmed_end_is_original_end (s.2 ++ [x]) s.1 budget

def sessionJobBuffer (k : Model.CardOccurrence) (job : Model.JobId) : Smh.Refinement
    (Model.sessionProtocol (Model.startSessionJob k job) (fun e : Model.FollowOp => match e with
      | .crash => .restart | op => .signal k (.job job op)))
    (Model.followBuffer (some (true,[]))) :=
  Model.jobBufferProjection k job

/-- Even when a bounded ring evicts the oldest chunks, its end cursor is
    the UTF-8 size of the chunks accepted by the session job before settlement. -/
theorem live_job_matches_ring_end (k : Model.CardOccurrence) (job : Model.JobId)
    (budget : Nat) (chunks : List String) :
    let initial := Model.startSessionJob k job
    let session := (Model.sessionProtocol initial (fun x => .signal k (.job job (.append x)))).run chunks
    let ring := chunks.foldl (writeRing budget) (0,[])
    ((session.surfaces k).jobs job).map (fun p => (p.2.map String.utf8ByteSize).sum) =
      some (ring.1 + (ring.2.map String.utf8ByteSize).sum) := by
  let feed := fun x => Model.SessionOp.signal k (.job job (.append x))
  have advance (s : Model.SessionState) (buf : List String) (r : Nat × List String)
      (live : (s.surfaces k).jobs job = some (true,buf))
      (offset : (buf.map String.utf8ByteSize).sum = r.1 + (r.2.map String.utf8ByteSize).sum)
      (xs : List String) :
      let out := xs.foldl (fun st x => Model.sessionStep st (feed x)) s
      let ring := xs.foldl (writeRing budget) r
      ((out.surfaces k).jobs job).map (fun p => (p.2.map String.utf8ByteSize).sum) =
        some (ring.1 + (ring.2.map String.utf8ByteSize).sum) := by
    induction xs generalizing s buf r with
    | nil => simp [live,offset]
    | cons x xs ih =>
      apply ih _ (buf ++ Model.jobChunk x)
      · simp [feed,Model.sessionStep,Model.surfaceStep,Model.putAt,Model.followBuffer,live]
      · rw [writeRing,trimmed_end_is_original_end]
        by_cases empty : x = "" <;> simp [Model.jobChunk,empty,List.map_append,List.sum_append,offset,Nat.add_assoc]
  exact advance _ [] (0,[]) (by simp [Model.sessionProtocol,Model.startSessionJob,Model.sessionStep,Model.liveOccurrence,Model.insertRun,Model.surfaceStep,Model.putAt]) rfl chunks

theorem sessionJobBufferMixed (k : Model.CardOccurrence) (job : Model.JobId) :
    (Model.surfaceSlice k).Tracks ((sessionJobBuffer k job).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

def sessionJobBufferExecution (k : Model.CardOccurrence) (job : Model.JobId) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution (Model.surfaceSlice k) (sessionJobBuffer k job) (Model.jobBufferDecoder k job)) :=
  Model.protocolExecutionProjection (Model.surfaceSlice k) (sessionJobBuffer k job) (sessionJobBufferMixed k job) (Model.jobBufferDecoder k job)

theorem ringEndRefinementInHost (budget : Nat) :
    Model.HostSubstitution (ringEndRefinement budget) :=
  Model.substituteInHost _

theorem sessionJobBufferInHost (k : Model.CardOccurrence) (job : Model.JobId) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionJobBufferExecution k job)) :=
  Model.replayInHost _

end Unit40
