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

structure Chunk where
  atByte : Nat
  value : String
  deriving FromJson
structure Frame where
  chunks : List Chunk
  next : Nat
  lossy : Bool
  deriving FromJson
structure Trace where
  cursor : Nat
  earliest : Nat
  frames : List Frame
  terminal : Nat
  eofFrames : Nat
  deriving FromJson

def judge (mode : String) (t : Trace) : Option String := Id.run do
  if !["retained","evicted"].contains mode then return some "mode"
  let gap := mode == "evicted"
  if t.cursor != "头\n".utf8ByteSize || t.earliest != (if gap then 10 else 0) then return some "anchor"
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
  if values.reverse != ((if gap then [] else ["甲甲"]) ++ ["乙乙","丙丙","Z"]) then return some "wrong output"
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
  if !["retained","evicted"].contains mode || s.cursor != 4 || s.earliest != (if mode == "evicted" then 10 else 0) then return some "anchor"
  if s.notice != lost s.cursor s.earliest then return some "gap notice"
  if s.text != (["头"] ++ (if s.notice then [] else ["甲甲"]) ++ ["乙乙","丙丙"]) then return some "displayed chunks"
  return none
end Unit40
