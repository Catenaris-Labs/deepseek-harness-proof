import «DownloadProgram.types»
import Unit45

namespace DshDownload

/-- The local provider receives Node buffers in order. A throw yields none.
    On normal EOF Buffer.concat returns their concatenation. -/
def stream (cap : Nat) (out : List UInt8) : List (List UInt8) → Option (List UInt8)
  | [] => some out
  | chunk :: rest =>
      if Pure.streamTooLarge (Pure.addChunk out.length chunk.length) cap then none
      else stream cap (out ++ chunk) rest

def read (cap stat : Nat) (chunks : List (List UInt8)) :=
  if Pure.statTooLarge stat cap then none else stream cap [] chunks

private theorem stream_agrees (cap : Nat) (chunks : List (List UInt8)) (out : List UInt8)
    (fits : out.length ≤ cap) :
    stream cap out chunks = Unit45.downloadBytes cap (out ++ chunks.flatten) := by
  induction chunks generalizing out with
  | nil => simp [stream, Unit45.downloadBytes, Unit45.deliver, fits]
  | cons chunk rest ih =>
    have guard : Pure.streamTooLarge (Pure.addChunk out.length chunk.length) cap =
        decide (cap < (out ++ chunk).length) := by
      simp [Pure.streamTooLarge, Pure.addChunk]
      omega
    rw [stream, guard]
    simp only [decide_eq_true_eq]
    by_cases h : cap < (out ++ chunk).length
    · have large : cap < (out ++ (chunk :: rest).flatten).length := by simp_all; omega
      rw [ite_eq_left h, Unit45.downloadBytes, Unit45.deliver, ite_eq_right (Nat.not_le_of_gt large)]
    · rw [ite_eq_right h, ih _ (Nat.le_of_not_gt h), List.flatten_cons, List.append_assoc]

/-- For a stable stat and a successful non-aborted stream, the model and
    provider agree for every partition of the file into chunks. -/
theorem agrees (cap : Nat) (chunks : List (List UInt8)) :
    read cap chunks.flatten.length chunks = Unit45.downloadBytes cap chunks.flatten := by
  have test (n : Nat) : Pure.statTooLarge n cap = decide (cap < n) := by
    simp [Pure.statTooLarge]
  rw [read, test]
  simp only [decide_eq_true_eq]
  by_cases h : cap < chunks.flatten.length
  · rw [ite_eq_left h, Unit45.downloadBytes, Unit45.deliver, ite_eq_right (Nat.not_le_of_gt h)]
  · rw [ite_eq_right h, stream_agrees cap chunks [] (by simp), List.nil_append]

theorem exact_bytes (cap : Nat) (chunks : List (List UInt8)) (received : List UInt8) :
    read cap chunks.flatten.length chunks = some received ↔
    chunks.flatten.length ≤ cap ∧ chunks.flatten = received := by
  rw [agrees]
  exact Unit45.successful_download_has_exact_bytes _ _ _

theorem extension_refused (cap : Nat) (before extra : List (List UInt8)) (h : cap < before.flatten.length) :
    read cap (before ++ extra).flatten.length (before ++ extra) = none := by
  rw [agrees, List.flatten_append]
  exact Unit45.extending_oversized_file_stays_refused _ _ _ h

end DshDownload
