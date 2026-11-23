import Model
import Lean.Data.Json
open Lean
namespace Unit40

/-- Absolute UTF-8 byte offsets, measured at a reconnect before further writes. -/
def start (cursor earliest : Nat) := max cursor earliest
def lost (cursor earliest : Nat) := decide (cursor < earliest)

theorem retained (c e : Nat) (h : e ≤ c) : start c e = c ∧ lost c e = false := by
  simp [start, lost, Nat.max_eq_left h, Nat.not_lt_of_ge h]
theorem evicted (c e : Nat) (h : c < e) : start c e = e ∧ lost c e = true := by
  simp [start, lost, Nat.max_eq_right (Nat.le_of_lt h), h]
theorem resume_remaining (c e endPos : Nat) (h : start c e ≤ endPos) :
    start c e + (endPos - start c e) = endPos := by omega
theorem eof (p e : Nat) (h : e ≤ p) : start p e = p ∧ p - start p e = 0 := by
  simp [(retained p e h).1]

/-- In the fixture the ring holds whole chunks. Drop entire oldest chunks
    until the suffix fits, tracking absolute UTF-8 offsets. -/
def trim (budget : Nat) (base : Nat) : List String → Nat × List String
  | [] => (base, [])
  | x :: xs =>
    if x.utf8ByteSize + (xs.map String.utf8ByteSize).sum ≤ budget then (base, x :: xs)
    else trim budget (base + x.utf8ByteSize) xs

theorem trimmed_end_is_original_end (xs : List String) (base budget : Nat) :
    (trim budget base xs).1 + ((trim budget base xs).2.map String.utf8ByteSize).sum =
      base + (xs.map String.utf8ByteSize).sum := by
  induction xs generalizing base with
  | nil => simp [trim]
  | cons x xs ih =>
    simp only [trim]; split
    · rfl
    · rw [ih]; simp [Nat.add_assoc]

/-- Read from a chunk-boundary cursor. All chunks in this projection fit
    individually in the ring. -/
def readChunks (cursor offset : Nat) : List String → List String
  | [] => []
  | chunk :: rest =>
    if cursor ≤ offset then chunk :: rest
    else readChunks cursor (offset + chunk.utf8ByteSize) rest

theorem read_after_eviction_returns_retained_suffix (xs : List String) (cursor base : Nat)
    (evicted : cursor ≤ base) : readChunks cursor base xs = xs := by
  cases xs <;> simp [readChunks, evicted]

def reconnectRing (budget : Nat) := trim budget 0 ["头\n","甲甲","乙乙","丙丙"]

structure Chunk where
  atByte : Nat
  value : String
  deriving FromJson
structure Frame where
  chunks : List Chunk
  next : Nat
  lossy : Bool
  deriving FromJson
structure JobFollowTrace where
  cursor : Nat
  earliest : Nat
  frames : List Frame
  terminal : Nat
  eofFrames : Nat
  deriving FromJson

def judge (mode : String) (t : JobFollowTrace) : Option String := Id.run do
  if !["retained","evicted"].contains mode then return some "mode"
  let gap := mode == "evicted"
  if t.cursor != "头\n".utf8ByteSize || t.earliest != (reconnectRing (if gap then 12 else 64)).1 then return some "anchor"
  let mut pos := start t.cursor t.earliest
  let mut first := true
  let mut values := []
  for f in t.frames do
    if f.chunks.isEmpty || f.lossy != (first && lost t.cursor t.earliest) then return some "loss flag"
    for c in f.chunks do
      if c.atByte != pos then return some "discontinuous bytes"
      values := c.value :: values
      pos := pos + c.value.utf8ByteSize
    if f.next != pos then return some "wrong next"
    first := false
  let (base, chunks) := reconnectRing (if gap then 12 else 64)
  if values.reverse != readChunks t.cursor base chunks ++ ["Z"] then return some "wrong output"
  if t.terminal != pos || t.eofFrames != 0 then return some "wrong end"
  return none
end Unit40

namespace Unit40
structure Screen where
  cursor : Nat
  earliest : Nat
  notice : Bool
  text : List String
  deriving FromJson

theorem reconnect_gap_iff (c e : Nat) : lost c e = true ↔ c < e := by simp [lost]

def judgeScreen (mode : String) (s : Screen) : Option String := Id.run do
  if !["retained","evicted"].contains mode || s.cursor != 4 || s.earliest != (reconnectRing (if mode == "evicted" then 12 else 64)).1 then return some "anchor"
  if s.notice != lost s.cursor s.earliest then return some "gap notice"
  let (base, chunks) := reconnectRing (if mode == "evicted" then 12 else 64)
  if s.text != ["头"] ++ readChunks s.cursor base chunks then return some "displayed chunks"
  return none
def followStages (cap : Nat) : List Json := Id.run do
  let head := "头\n"
  let cursor := head.utf8ByteSize
  let (base, kept) := reconnectRing cap
  let retained := readChunks cursor base kept
  let endAt := base + (kept.map String.utf8ByteSize).sum
  let event := fun (k : String) (n : Nat) (label : String) => Json.arr #[toJson k, toJson n, toJson label]
  let chunks := fun (xs : List String) (atByte : Nat) => Id.run do
    let mut pos := atByte
    let mut out : List Json := []
    for text in xs do
      out := out ++ [event (if ["甲甲","丙丙"].contains text then "stderr" else "stdout") pos text]
      pos := pos + text.utf8ByteSize
    return out
  let first := [event "opened" 0 "running"] ++ chunks [head] 0
  let resumed := [event "opened" cursor "running"] ++
    (if lost cursor base then [event "gap" base ""] else []) ++ chunks retained (start cursor base)
  let eof := endAt + "Z".utf8ByteSize
  return [toJson first, toJson resumed, toJson (resumed ++ chunks ["Z"] endAt ++ [event "status" eof "completed"]),
    toJson [event "opened" eof "completed", event "status" eof "completed"]]

def screenStages (cap : Nat) : List Json :=
  let (base, kept) := reconnectRing cap
  let frame := fun (xs : List String) (gap : Bool) => Json.mkObj [("text",toJson xs), ("notice",toJson gap)]
  [frame ["头"] false, frame ["头"] false, frame (["头"] ++ readChunks 4 base kept) (lost 4 base)]

/-- Read resumes at the later of the requested and earliest retained offset. -/
def sharedRefinement (cursor : Nat) : Smh.FnRefinement
    (Model.byteWindow cursor) (fun earliest => (start cursor earliest, lost cursor earliest)) where
  input := id
  output := id
  agrees := by
    intro x
    rfl

def writeRing (budget : Nat) (s : Nat × List String) (chunk : String) :=
  trim budget s.1 (s.2 ++ [chunk])

def ringEndRefinement (budget : Nat) : Smh.Refinement
    (⟨(0,[]),writeRing budget⟩ : Smh.Machine (Nat × List String) String) Model.byteCursor where
  state s := s.1 + (s.2.map String.utf8ByteSize).sum
  event chunk := some chunk.utf8ByteSize
  init := rfl
  step s x := by
    simpa [writeRing, Model.byteCursor, List.map_append, List.sum_append, Nat.add_assoc] using
      trimmed_end_is_original_end (s.2 ++ [x]) s.1 budget

end Unit40
