import FileReport
import «FileWatchProgram.types»

namespace HarnessSecurity.FileWatch
open Pure FileReport

/-- A follower may be woken by either the native watcher or an fs/observed event.
    The payload and the display spelling are included to state erasure explicitly. -/
structure Wake where
  key : String
  display : String
  version : Option String
  deriving Repr, DecidableEq

structure Info where
  kind : String
  version : String
  deriving Repr, DecidableEq

/-- none in the outer Option is an unsuccessful read. some none is a
    successful read of a missing entry. inside is the current directory check. -/
structure Sample where
  read : Option (Option Info)
  inside : Bool
  cancelled : Bool
  deriving Repr, DecidableEq

structure Change where
  absolutePath : String
  version : Option String
  deriving Repr, DecidableEq

def frame (key : String) (s : Sample) : Option Change := do
  let current ← s.read
  guard (!watchForbidden ((current.map Info.kind).getD "") s.inside && !s.cancelled)
  return ⟨key,current.map Info.version⟩

/-- Finite prefix after ready. The caller supplies items drained from this
    follower's queue and stat results in read order. A failed read or an
    observed abort prevents delivery of this frame and all later ones. -/
def drain (key : String) : List Wake → List Sample → List Change
  | [], _ => []
  | w :: ws, ss => if watchSkip w.key key then drain key ws ss else
    match ss with
    | [] => []
    | s :: rest => match frame key s with
      | none => []
      | some f => f :: drain key ws rest

def reads (key : String) : Nat → List Sample → List Change
  | n+1, s::ss => match frame key s with
    | none => []
    | some f => f :: reads key n ss
  | _, _ => []

def relevant (key : String) (w : Wake) := w.key == key

theorem drain_by_count (key : String) (ws : List Wake) (ss : List Sample) :
    drain key ws ss = reads key (ws.filter (relevant key)).length ss := by
  induction ws generalizing ss with
  | nil => simp [drain,reads]
  | cons w rest ih =>
    by_cases eq : w.key = key
    · cases ss with
      | nil => simp [drain,reads,watchSkip,relevant,eq]
      | cons s tail =>
        cases h : frame key s <;> simp [drain,reads,watchSkip,relevant,eq,h,ih]
    · simp [drain,watchSkip,relevant,eq,ih]

theorem unrelated_and_payload_independent (key : String) (a b : List Wake) (ss : List Sample)
    (same : (a.filter (relevant key)).length = (b.filter (relevant key)).length) :
    drain key a ss = drain key b ss := by rw [drain_by_count,drain_by_count,same]

theorem frame_iff (key : String) (s : Sample) (f : Change) :
    frame key s = some f ↔ ∃ info, s.read = some info ∧ s.cancelled = false ∧
      (∀ item, info = some item → item.kind = "directory" → s.inside = true) ∧
      f = ⟨key,info.map Info.version⟩ := by
  cases read : s.read with
  | none => simp [frame,read]
  | some current =>
    cases current with
    | none =>
      cases hc : s.cancelled <;> simp [frame,read,guard,watchForbidden,hc]
      grind
    | some info =>
      by_cases dir : info.kind = "directory" <;> cases hc : s.cancelled <;> cases hi : s.inside <;>
        simp [frame,read,watchForbidden,dir,hc,hi] <;> grind

private theorem position (key : String) (n : Nat) (ss : List Sample) (i : Nat) (f : Change)
    (hit : (reads key n ss)[i]? = some f) : ∃ s, ss[i]? = some s ∧ frame key s = some f := by
  induction n generalizing ss i with
  | zero => simp [reads] at hit
  | succ n ih =>
    cases ss with
    | nil => simp [reads] at hit
    | cons s rest =>
      cases h : frame key s with
      | none => simp [reads,h] at hit
      | some out =>
        cases i with
        | zero => simp [reads,h] at hit; exact ⟨s,by simp,h.trans (congrArg some hit)⟩
        | succ i => exact ih rest i (by simpa [reads,h] using hit)

theorem observed_frame (key : String) (ws : List Wake) (ss : List Sample) (i : Nat) (f : Change)
    (hit : (drain key ws ss)[i]? = some f) :
    ∃ s info, ss[i]? = some s ∧ s.read = some info ∧ s.cancelled = false ∧
      (∀ item, info = some item → item.kind = "directory" → s.inside = true) ∧
      f = ⟨key,info.map Info.version⟩ := by
  rw [drain_by_count] at hit
  obtain ⟨s,atIndex,found⟩ := position _ _ _ _ _ hit
  obtain ⟨info,ok,live,dir,eq⟩ := (frame_iff ..).1 found
  exact ⟨s,info,atIndex,ok,live,dir,eq⟩

def editWake (n : Note) : Wake := ⟨n.target.key,n.target.display,some n.version⟩

/-- When this listener receives the edit notification, only the edit tool's
    first resolved key selects the follower. Its version is read independently. -/
theorem edit_notice_delivery (r : Run) (stat : String → Option String) (sent : Bool)
    (n : Note) (received : (report r stat sent).notice = some n)
    (watched : String) (s : Sample) (f : Change) :
    f ∈ drain watched [editWake n] [s] ↔ ∃ p, applied r = some p ∧
      p.active.initial.key = watched ∧ frame watched s = some f := by
  obtain ⟨p,done,rfl⟩ := (notice_iff ..).1 received
  by_cases eq : p.active.initial.key = watched <;> cases h : frame watched s <;>
    simp [drain,editWake,notice,watchSkip,done,eq,h]
  grind

theorem native_edit_notice_delivery (r : Run) (stat : String → StatResult) (normal : Bool)
    (n : Note) (received : (nativeReport r stat normal).notice = some n)
    (watched : String) (s : Sample) (f : Change) :
    f ∈ drain watched [editWake n] [s] ↔ ∃ p observed, applied (beforeReadback r) = some p ∧
      probe (stat p.actual.key) = some observed ∧ p.active.initial.key = watched ∧ frame watched s = some f := by
  obtain ⟨p,version,done,probeOk,rfl⟩ := (native_notice_iff ..).1 received
  by_cases eq : p.active.initial.key = watched <;> cases h : frame watched s <;>
    simp [drain,editWake,notice,watchSkip,done,probeOk,eq,h]
  grind

end HarnessSecurity.FileWatch
