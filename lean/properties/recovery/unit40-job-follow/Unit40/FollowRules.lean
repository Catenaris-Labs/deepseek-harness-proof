import Lean.Data.Json

/-! Independent judge for J1–J4 of `spec/recovery/unit40-job-follow.md` on the Web follow
observation of `evidence/recovery/unit40-job-follow/job-follow.e2e.ts`. It reads the ring
mode and the observation and does not use the semantic model.

Fixture facts: the job writes `头\n` (bytes 0–3) to stdout; after the first follower
disconnects it writes `甲甲` (stderr, bytes 4–9), `乙乙` (stdout, 10–15) and `丙丙`
(stderr, 16–21); after the second follower is attached it writes `Z` (stdout, byte 22)
and completes. The ring keeps 64 bytes (`retained`) or 12 (`evicted`, which keeps only
the last two chunks); a frame carries at most 6 bytes. Timelines list `opened` (from,
status), output chunks (channel, byte, text), a `gap` (first byte kept) and `status`
(total, status) for: the first follower, the reconnected follower before and after the
job ends, and a follower reconnecting at the end. Frames are the reconnected follower's
output frames as delivered. -/

open Lean

namespace Unit40.FollowRules

structure Input where
  mode : String
  deriving FromJson

abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def arr (j : Json) : List Json := (j.getArr?.toOption.map Array.toList).getD []
def nat (n : Nat) : Json := toJson n
def ev (kind : String) (n : Nat) (label : String) : Json := Json.arr #[Json.str kind, nat n, Json.str label]

/-- J1 J3: the bytes the ring still holds when the follower reconnects at byte 4. -/
def earliest (i : Input) : Nat := if i.mode == "evicted" then 10 else 0

def retained (i : Input) : List Json :=
  (if i.mode == "evicted" then [] else [ev "stderr" 4 "甲甲"]) ++ [ev "stdout" 10 "乙乙", ev "stderr" 16 "丙丙"]

/-- J2–J4: the reconnected follower starts at its cursor, reports a gap exactly when
that cursor was evicted, delivers each retained byte once in order, then the job's tail
and one terminal status; a follower at the end gets only the status. -/
def timelines (i : Input) (o : Json) : Bool :=
  let gap := if i.mode == "evicted" then [ev "gap" 10 ""] else []
  let resumed := [ev "opened" 4 "running"] ++ gap ++ retained i
  get o "timelines" == Json.arr #[Json.arr #[ev "opened" 0 "running", ev "stdout" 0 "头\n"],
    Json.arr resumed.toArray, Json.arr (resumed ++ [ev "stdout" 22 "Z", ev "status" 23 "completed"]).toArray,
    Json.arr #[ev "opened" 23 "completed", ev "status" 23 "completed"]]

/-- J2 J3 on the frames: contiguous bytes from the first kept one, the loss flag only on
the first frame and only after eviction, each frame's `next` at its end, and no frame
larger than the limit. -/
def frames (i : Input) (o : Json) : Bool :=
  let rec go (pos : Nat) (first : Bool) : List Json → Option Nat
    | [] => some pos
    | f :: rest =>
      let chunks := arr (get f "chunks")
      let lossy := get f "lossy" == toJson true
      if chunks.isEmpty || lossy != (first && i.mode == "evicted") then none else
      let fin := chunks.foldl (fun (acc : Option Nat) c => acc.bind fun p =>
        if get c "atByte" == nat p then
          (get c "value").getStr?.toOption.map fun s => p + s.utf8ByteSize
        else none) (some pos)
      match fin with
      | some e => if get f "next" == nat e && e - pos ≤ 6 then go e false rest else none
      | none => none
  go (max 4 (earliest i)) true (arr (get o "frames")) == some 23

def Spec (i : Input) (o : Answer) : Prop :=
  (get o "cursor" == nat 4 && get o "earliest" == nat (earliest i) && get o "terminal" == nat 23 &&
    get o "eofFrames" == nat 0 && timelines i o && frames i o) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit40.FollowRules
