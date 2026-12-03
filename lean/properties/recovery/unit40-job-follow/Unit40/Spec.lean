import Unit40.Proofs

/-! The rules of `spec/recovery/unit40-job-follow.md` as theorems about the model.

`writeRing` and `trim` keep a job's bounded output ring; `start`, `lost` and `readChunks`
are a read from an absolute cursor. The original `2e39e70` and the fork `254a15c` agree on
this unit: its comparison shows no difference and no judge rejection on either. -/

open Lean

namespace Unit40.Spec

/-- J1: trimming the ring keeps its absolute end; a live job's ring matches its Session's
buffer. -/
theorem j1_ring_end (xs : List String) (base budget : Nat) :
    (trim budget base xs).1 + ((trim budget base xs).2.map String.utf8ByteSize).sum =
      base + (xs.map String.utf8ByteSize).sum :=
  trimmed_end_is_original_end (xs := xs) (base := base) (budget := budget)

theorem j1_live (k : Model.CardOccurrence) (job : Model.JobId)
    (budget : Nat) (chunks : List String) :
    let initial := Model.startSessionJob k job
    let session := (Model.sessionProtocol initial (fun x => .signal k (.job job (.append x)))).run chunks
    let ring := chunks.foldl (writeRing budget) (0,[])
    ((session.surfaces k).jobs job).map (fun p => (p.2.map String.utf8ByteSize).sum) =
      some (ring.1 + (ring.2.map String.utf8ByteSize).sum) :=
  live_job_matches_ring_end (k := k) (job := job) (budget := budget) (chunks := chunks)


/-- J2: a read resumes from its cursor and ends at the stream end. -/
theorem j2_resume (c e endPos : Nat) (h : start c e ≤ endPos) :
    start c e + (endPos - start c e) = endPos :=
  resume_remaining (c := c) (e := e) (endPos := endPos) (h := h)

theorem j2_eof (p e : Nat) (h : e ≤ p) : start p e = p ∧ p - start p e = 0 :=
  eof (p := p) (e := e) (h := h)


/-- J3: a cursor before the earliest kept byte is reported as a gap, and only then. -/
theorem j3_retained (c e : Nat) (h : e ≤ c) : start c e = c ∧ lost c e = false :=
  retained (c := c) (e := e) (h := h)

theorem j3_evicted (c e : Nat) (h : c < e) : start c e = e ∧ lost c e = true :=
  evicted (c := c) (e := e) (h := h)

theorem j3_gap_iff (c e : Nat) : lost c e = true ↔ c < e :=
  reconnect_gap_iff (c := c) (e := e)

theorem j3_suffix (xs : List String) (cursor base : Nat)
    (evicted : cursor ≤ base) : readChunks cursor base xs = xs :=
  read_after_eviction_returns_retained_suffix (xs := xs) (cursor := cursor) (base := base) (evicted := evicted)


/-- J4: a follower resuming at a chunk boundary is given only the chunks after it, never one
it already received. -/
theorem j4_no_repeat (pre rest : List String) (offset : Nat) (nonempty : ∀ x ∈ pre, 0 < x.utf8ByteSize) :
    readChunks (offset + (pre.map String.utf8ByteSize).sum) offset (pre ++ rest) = rest := by
  induction pre generalizing offset with
  | nil => cases rest <;> simp [readChunks]
  | cons x xs ih =>
    have hx := nonempty x (by simp)
    have tail : ∀ y ∈ xs, 0 < y.utf8ByteSize := fun y hy => nonempty y (by simp [hy])
    have skip : ¬ offset + (x.utf8ByteSize + (xs.map String.utf8ByteSize).sum) ≤ offset := by omega
    simp only [List.cons_append, readChunks, List.map_cons, List.sum_cons, skip, ↓reduceIte]
    have := ih (offset + x.utf8ByteSize) tail
    rwa [Nat.add_assoc] at this

/-- J4 on the Web fixture: after the first follower read `头\n`, the resumed follower gets the
remaining retained chunks and the terminal chunk `Z` once, whether or not the ring evicted
the cursor. -/
theorem j4_fixture_retained :
    readChunks "头\n".utf8ByteSize (reconnectRing 64).1 (reconnectRing 64).2 ++ ["Z"] = ["甲甲", "乙乙", "丙丙", "Z"] := by
  decide

theorem j4_terminal_once (cap : Nat) (h : cap = 12 ∨ cap = 64) :
    (readChunks "头\n".utf8ByteSize (reconnectRing cap).1 (reconnectRing cap).2 ++ ["Z"]).count "Z" = 1 := by
  rcases h with rfl | rfl <;> decide

end Unit40.Spec
