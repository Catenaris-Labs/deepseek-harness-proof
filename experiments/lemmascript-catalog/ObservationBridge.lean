import «Observations.types»
import RegisteredFileVersion
import Unit40

namespace DshMedia
open Unit25

/-- Successful authorized GET after resolve/stat/size checks. The older route
    obtains its token from stat; the fixed route snapshots before hashing. -/
def get (fixed : Bool) (digest : List UInt8 → String) (url : Option String)
    (stat : String) (bytes : List UInt8) : MediaResult :=
  if fixed then
    if Pure.fixedRedirect url (digest bytes) then .redirect (digest bytes) else .ok bytes
  else
    if Pure.oldRedirect url stat then .redirect stat else .ok bytes

theorem fixed_agrees (digest url stat bytes) :
    get true digest url stat bytes = serveSnapshot digest url bytes := by
  cases url with
  | none => rfl
  | some token =>
    by_cases h : token = digest bytes <;> simp [get, Pure.fixedRedirect, serveSnapshot, h]

theorem old_agrees (digest url stat bytes) :
    get false digest url stat bytes = serveSeparateReads url stat bytes := by
  cases url with
  | none => rfl
  | some token =>
    by_cases h : token = stat <;> simp [get, Pure.oldRedirect, serveSeparateReads, h]

theorem binds (digest : List UInt8 → String) (old fresh : List UInt8) (h : digest old ≠ digest fresh) :
    (∀ url bytes, UrlBindsBody digest url (get true digest url (digest old) bytes)) ∧
    ∃ url body, get false digest url (digest old) fresh = .ok body ∧ ¬ UrlBindsBody digest url (.ok body) := by
  simpa only [fixed_agrees, old_agrees] using snapshot_binds_but_split_read_can_violate digest old fresh h

theorem same_url (digest url stat a b x y)
    (first : get true digest url stat a = .ok x) (second : get true digest url stat b = .ok y) :
    digest x = digest y := by
  rw [fixed_agrees] at first second
  exact two_snapshot_reads_at_same_url digest url a b x y first second

open FileVersionCertificate in
theorem versions_frame (stat body : Payload) (url : Url) :
    let digest := fun _ : List UInt8 => token body
    let observed := fun b => get b digest (requested url) (token stat) (bytes body)
    observed true = observed false ↔ trigger stat body = false := by
  change get true _ _ _ _ = get false _ _ _ _ ↔ _
  rw [fixed_agrees, old_agrees]
  exact frame stat body url

end DshMedia

/-- The cursor and first surviving offset are nonnegative byte offsets in the
    representable JS integer range. The arithmetic identity holds for all Nat. -/
theorem dsh_reconnect_gap (cursor earliest : Nat) :
    Pure.lostBytes cursor earliest = true ↔ cursor < earliest := by
  have agrees : Pure.lostBytes cursor earliest = Unit40.lost cursor earliest := by
    simp [Pure.lostBytes, Unit40.lost, Model.byteWindow]
  rw [agrees]
  exact Unit40.reconnect_gap_iff cursor earliest

namespace DshMedia
open Unit25 Model

private def toReply : MediaResult → MediaReply
  | .redirect version => .redirect version
  | .ok bytes => .ok bytes

private theorem get_agrees_send (fixed : Bool) (digest : List UInt8 → String)
    (url : Option String) (captured current : List UInt8) :
    some (toReply (get fixed digest url (digest captured) (if fixed then captured else current))) =
      sendFile fixed digest ⟨current,some (url,captured)⟩ := by
  cases fixed <;> simp only [ite_true, ite_false, Bool.false_eq_true, fixed_agrees, old_agrees]
  all_goals
    by_cases h : url = some (digest captured) <;>
      simp [serveSnapshot, serveSeparateReads, sendFile, toReply, h]

/-- The replacement occurs after the old metadata read or the new snapshot.
    The old stat token is represented by digest(captured) in the common model. -/
theorem replaced (s : SessionState) (digest : List UInt8 → String) (replacement : List UInt8)
    (different : digest replacement ≠ digest s.file.file) :
    let url := some (digest s.file.file)
    (some (toReply (get true digest url (digest s.file.file) s.file.file)) = some (.ok s.file.file)) ∧
    (some (toReply (get false digest url (digest s.file.file) replacement)) = some (.ok replacement)) ∧
    digest replacement ≠ digest s.file.file := by
  dsimp only
  have h := send_after_replace s digest replacement different
  change sendFile true digest ⟨replacement,some (some (digest s.file.file),s.file.file)⟩ = _ ∧
      sendFile false digest ⟨replacement,some (some (digest s.file.file),s.file.file)⟩ = _ ∧ _ at h
  exact ⟨(get_agrees_send true digest _ s.file.file replacement).trans h.1,
         (get_agrees_send false digest _ s.file.file replacement).trans h.2.1,h.2.2⟩

end DshMedia

namespace DshRing
open Unit40

private def dropWhole (n cap count : Nat) := Pure.evictHead n cap count

/-- Project onto absolute end offsets. A singleton may keep a UTF-8-safe
    suffix. Its length comes from Node; every suffix has length ≤ the chunk. -/
def endOffset (tailBytes : String → Nat) (cap base : Nat) : List String → Int
  | [] => base
  | x :: rest =>
    let size := x.utf8ByteSize
    let total := size + (rest.map String.utf8ByteSize).sum
    if dropWhole total cap (rest.length + 1) then
      endOffset tailBytes cap (base + size) rest
    else if rest.isEmpty && decide (cap < size) then
      Pure.shiftedOffset base size (tailBytes x) + tailBytes x
    else (base + total : Nat)

private theorem evict (n cap count : Nat) : dropWhole n cap count = decide (cap < n ∧ 1 < count) := by
  apply Bool.eq_iff_iff.mpr
  simp [dropWhole, Pure.evictHead]

private theorem end_agrees (tailBytes : String → Nat) (cap base : Nat) (xs : List String) :
    endOffset tailBytes cap base xs =
      ((trim cap base xs).1 + ((trim cap base xs).2.map String.utf8ByteSize).sum : Nat) := by
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih =>
    rw [endOffset, trim]
    simp only [evict, decide_eq_true_eq]
    cases xs with
    | nil =>
      by_cases h : cap < x.utf8ByteSize
      · simp [h, Nat.not_le_of_gt h, trim, Pure.shiftedOffset]
      · simp [h, Nat.le_of_not_gt h]
    | cons y rest =>
      by_cases h : x.utf8ByteSize + ((y :: rest).map String.utf8ByteSize).sum ≤ cap
      · simp only [h, ite_true, List.isEmpty_cons, Bool.false_and,
          Bool.false_eq_true, ite_false]
        rw [ite_eq_right (by omega)]
        rfl
      · rw [ite_eq_right h, ite_eq_left (by constructor <;> simp_all)]
        exact ih _

theorem retained_end (tailBytes : String → Nat) (cap base : Nat) (xs : List String) :
    endOffset tailBytes cap base xs = (base + (xs.map String.utf8ByteSize).sum : Nat) := by
  rw [end_agrees, trimmed_end_is_original_end]

end DshRing
