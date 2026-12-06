import «FallbackRangeProgram.types»
import ProcessExit

namespace HarnessSecurity.FallbackRange
open ProcessExit

inductive Row where
  | other | quiet | live
  deriving DecidableEq, Repr

inductive Members where
  | unknown | quietOnly | executing
  deriving DecidableEq, Repr

/-- Rows describe the values actually read, in directory enumeration order. -/
def scan : List Row → Bool → Members
  | [], matched => if matched then .quietOnly else .unknown
  | .live :: _, _ => .executing
  | .quiet :: rest, _ => scan rest true
  | .other :: rest, matched => scan rest matched

def members (known : Row) (readable : Bool) (rows : List Row) : Members :=
  if known == .live then .executing else if readable then scan rows false else .unknown

private theorem scan_quiet (rows : List Row) (matched : Bool) :
    scan rows matched = .quietOnly ↔ Row.live ∉ rows ∧ (matched = true ∨ Row.quiet ∈ rows) := by
  induction rows generalizing matched with
  | nil => cases matched <;> decide
  | cons row rest ih => cases row <;> simp [scan, ih]

theorem linux_quiet_reads (known : Row) (readable : Bool) (rows : List Row) :
    members known readable rows = .quietOnly ↔ known ≠ .live ∧ readable = true ∧
      Row.live ∉ rows ∧ Row.quiet ∈ rows := by
  cases known <;> cases readable <;> simp [members, scan_quiet]

inductive Platform where
  | mac | linux | windows
  deriving DecidableEq, Repr

def Platform.label : Platform → String
  | .mac => "darwin" | .linux => "linux" | .windows => "win32"

inductive Probe where
  | present | absent | denied | otherError
  deriving DecidableEq, Repr

def Probe.code : Probe → String
  | .present => "" | .absent => "ESRCH" | .denied => "EPERM" | .otherError => "other"

structure Read where
  pid : Bool
  directSettled : Bool
  exitPending : Bool
  signalPending : Bool
  probe : Probe
  member : Members
  deriving DecidableEq, Repr

/-- A fresh read before the owner's first stop. Later waits reuse that stop. -/
def alive (p : Platform) (r : Read) := Pure.fallbackAlive false r.pid p.label r.directSettled
  r.exitPending r.signalPending (r.probe == .present) r.probe.code (r.member == .quietOnly)

def directOver (r : Read) := !r.exitPending || !r.signalPending

/-- Exact alternatives accepted by the fallback implementation. -/
def stopEvidence (p : Platform) (r : Read) : Bool :=
  !r.pid || (if p == .windows then directOver r else
    r.probe == .absent || (r.probe == .otherError && directOver r) ||
    (r.probe == .present && p == .linux && r.directSettled && r.member == .quietOnly))

theorem exact_stop_evidence (p : Platform) (r : Read) : alive p r = false ↔ stopEvidence p r = true := by
  obtain ⟨pid, settled, ex, sig, probe, member⟩ := r
  cases p <;> cases probe <;> cases pid <;>
    simp [alive, Platform.label, Probe.code, stopEvidence, directOver, Pure.fallbackAlive] <;> grind

theorem posix_denied_keeps_waiting (p : Platform) (r : Read)
    (posix : p ≠ .windows) (pid : r.pid = true) (denied : r.probe = .denied) : alive p r = true := by
  cases p <;> simp_all [alive, Platform.label, Probe.code, Pure.fallbackAlive]

/-- At this read, assume that probing a group with an executing member can
    report presence or lack of permission. Where Linux additionally reads
    the process table, require coverage of at least one executing member.
    These are explicit platform observation assumptions. -/
theorem posix_stop_excludes_executing_member (p : Platform) (r : Read) (executing : Prop)
    (posix : p ≠ .windows) (pid : r.pid = true)
    (probeSound : executing → r.probe = .present ∨ r.probe = .denied)
    (tableCoverage : p = .linux → r.directSettled = true → r.probe = .present → executing →
      ∃ known readable rows, r.member = members known readable rows ∧
        (known = .live ∨ (readable = true ∧ Row.live ∈ rows)))
    (stop : stopEvidence p r = true) : ¬executing := by
  intro running
  rcases probeSound running with hp | hp
  · cases p with
    | windows => exact posix rfl
    | mac => simp [stopEvidence, pid, hp] at stop
    | linux =>
      have h : r.directSettled = true ∧ r.member = .quietOnly := by
        simpa [stopEvidence, pid, hp] using stop
      obtain ⟨known, readable, rows, hmember, visible⟩ := tableCoverage rfl h.1 hp running
      obtain ⟨uncached, _, noLive, _⟩ := (linux_quiet_reads known readable rows).mp (hmember.symm.trans h.2)
      rcases visible with cache | listed
      · exact uncached cache
      · exact noLive listed.2
  · have a := posix_denied_keeps_waiting p r posix pid hp
    have b := (exact_stop_evidence p r).mpr stop
    simp [a] at b

theorem default_ordinary_mode (p : Platform) (linuxScope winJob : Bool) :
    Pure.localContainment p.label "ordinary" linuxScope winJob =
      (match p with
       | .mac => "fallback"
       | .linux => if linuxScope then "linux-scope" else "fallback"
       | .windows => if winJob then "windows-job" else "fallback") := by
  cases p <;> cases linuxScope <;> cases winJob <;> decide

inductive Input where
  | poll (reading : Read)
  | callback (event : Event)
  deriving DecidableEq, Repr

/-- A check by signal() or the wait loop can establish the sticky stop.
    The owner's successful wait delivers a separate callback to the binding. -/
def callbacks (p : Platform) : Bool → List Input → List Event
  | _, [] => []
  | stopped, .poll r :: rest => callbacks p (stopped || !alive p r) rest
  | stopped, .callback e :: rest =>
    if e == .ownerOK && !stopped then callbacks p stopped rest else e :: callbacks p stopped rest

private theorem gated_callback (p : Platform) (trace : List Input)
    (h : Event.ownerOK ∈ callbacks p false trace) :
    ∃ r, Input.poll r ∈ trace ∧ alive p r = false := by
  induction trace with
  | nil => simp [callbacks] at h
  | cons head rest ih =>
    cases head with
    | poll r =>
      cases hr : alive p r with
      | false => exact ⟨r, by simp, hr⟩
      | true =>
        obtain ⟨w, hw, obs⟩ := ih (by simpa [callbacks, hr] using h)
        exact ⟨w, by simp [hw], obs⟩
    | callback e =>
      by_cases he : e = .ownerOK
      · obtain ⟨w, hw, obs⟩ := ih (by simpa [callbacks, he] using h)
        exact ⟨w, by simp [hw], obs⟩
      · obtain ⟨w, hw, obs⟩ := ih (by simpa [callbacks, he, Ne.symm he] using h)
        exact ⟨w, by simp [hw], obs⟩

private theorem without_callback (events : List Event) (s : State) (hs : s.observer ≠ .confirmed)
    (h : Event.ownerOK ∉ events) : (run false s events).observer ≠ .confirmed := by
  induction events generalizing s with
  | nil => exact hs
  | cons e es ih =>
    simp only [List.mem_cons, not_or] at h
    apply ih _ _ h.2
    obtain ⟨o, r, t, g⟩ := s
    cases e <;> cases o <;> cases r <;> cases t <;>
      simp_all [step, directSettled, observe, startTermination, confirmed, Pure.terminationStopped, Pure.retryExit]

/-- Apply to any prefix ending at removal. The witness is an actual sampled
    input of that prefix, including an earlier read reused by a later waiter. -/
theorem removed_has_backend_evidence (p : Platform) (trace : List Input)
    (removed : (run false {} (callbacks p false trace)).release = .removed) :
    ∃ r, Input.poll r ∈ trace ∧ stopEvidence p r = true := by
  have confirmedExit := removal_requires_confirmation false _ removed
  have occurred : Event.ownerOK ∈ callbacks p false trace := by
    apply Classical.byContradiction
    intro missing
    exact without_callback _ {} (by decide) missing confirmedExit
  obtain ⟨r, hr, obs⟩ := gated_callback p trace occurred
  exact ⟨r, hr, (exact_stop_evidence p r).mp obs⟩

end HarnessSecurity.FallbackRange
