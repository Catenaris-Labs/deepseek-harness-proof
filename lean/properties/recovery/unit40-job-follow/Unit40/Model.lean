import Model
import Lean.Data.Json

/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Unit40

attribute [local simp] Model.byteWindow

/-- Absolute UTF-8 byte offsets, measured at a reconnect before further writes. -/
def start (cursor earliest : Nat) := (Model.byteWindow cursor earliest).1

def lost (cursor earliest : Nat) := (Model.byteWindow cursor earliest).2

/-- In the fixture the ring holds whole chunks. Drop entire oldest chunks
    until the suffix fits, tracking absolute UTF-8 offsets. -/
def trim (budget : Nat) (base : Nat) : List String → Nat × List String
  | [] => (base, [])
  | x :: xs =>
    if x.utf8ByteSize + (xs.map String.utf8ByteSize).sum ≤ budget then (base, x :: xs)
    else trim budget (base + x.utf8ByteSize) xs

/-- Read from a chunk-boundary cursor. All chunks in this projection fit
    individually in the ring. -/
def readChunks (cursor offset : Nat) : List String → List String
  | [] => []
  | chunk :: rest =>
    if cursor ≤ offset then chunk :: rest
    else readChunks cursor (offset + chunk.utf8ByteSize) rest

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

def writeRing (budget : Nat) (s : Nat × List String) (chunk : String) :=
  trim budget s.1 (s.2 ++ [chunk])

end Unit40
