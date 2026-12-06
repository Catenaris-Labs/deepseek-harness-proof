import «SystemdScopeProgram.types»
import ProcessExit

namespace HarnessSecurity.SystemdScope
open ProcessExit

/-- The manager prints at most three named fields. A value keeps any
    subsequent '=' characters, just as slice(separator + 1) does. -/
private def fields (ls : List String) (acc : List (String × String)) :
    Option (List (String × String)) := do
  match ls with
  | [] => return acc
  | "" :: rest => fields rest acc
  | line :: rest =>
    let name :: value :: more := line.splitOn "=" | none
    if name == "" || acc.any (fun x => x.1 == name) then none else
      fields rest ((name, String.intercalate "=" (value :: more)) :: acc)

inductive Reply where
  | queryRejected | unreadable | badActive | missing | terminal | working (zeroTasks : Bool)
  deriving DecidableEq, Repr

def parsed (stdout : String) : Reply := Id.run do
  let some pairs := fields ((stdout.replace "\r\n" "\n").splitOn "\n") [] | return .unreadable
  let some load := pairs.lookup "LoadState" | return .unreadable
  let some active := pairs.lookup "ActiveState" | return .unreadable
  let tasks := pairs.lookup "TasksCurrent"
  if pairs.length != (if tasks.isSome then 3 else 2) then return .unreadable
  let mut zero := false
  if let some t := tasks then
    if t != "[not set]" then
      if t.isEmpty || !t.toList.all (fun c => '0' ≤ c && c ≤ '9') then return .unreadable
      zero := t.toList.all (· == '0')
  match Pure.scopeUnit load active with
  | "missing" => return .missing
  | "working" => return .working zero
  | "terminal" => return .terminal
  | "badActive" => return .badActive
  | _ => return .unreadable

structure Facts where
  stale : Bool := false
  consumedAtEntry : Bool := false
  consumedBySignal : Bool := false
  consumedAtAbsentCheck : Bool := false
  directAtEntry : Bool := true
  runningNow : Bool := true
  requestExists : Bool := true
  terminationRequested : Bool := false
  killFailed : Bool := false
  directBarrier : Bool := false
  deriving DecidableEq, Repr

structure Read extends Facts where
  reply : Reply
  deriving DecidableEq, Repr

/-- For a nonzero manager status, the source tests its missing-unit
    diagnostic against stdout plus stderr. The input records that test. -/
inductive Packet where
  | rejected | nonzero (missingDiagnostic : Bool) | stdout (text : String)
  deriving DecidableEq, Repr

def Packet.read (packet : Packet) (facts : Facts) : Read :=
  { toFacts := facts, reply := match packet with
    | .rejected => .queryRejected
    | .nonzero missing => if missing then .missing else .unreadable
    | .stdout text => parsed text }

theorem unit_identity (a b : String) :
    Pure.scopeLaunchArg a = Pure.scopeLaunchArg b ↔ Pure.scopeObservedUnit a = Pure.scopeObservedUnit b := by
  simp [Pure.scopeLaunchArg, Pure.scopeObservedUnit]

theorem loaded_terminal_fields (load active : String) :
    Pure.scopeUnit load active = "terminal" ↔ load = "loaded" ∧ (active = "inactive" ∨ active = "failed") := by
  simp [Pure.scopeUnit]; split_ifs <;> simp_all

inductive Action where
  | poll | error | requeryAfterDirect | stopMissing | stopTerminal | releaseEmpty
  deriving DecidableEq, Repr

/-- A signal during the asynchronous query may itself observe consumption.
    A loaded reply establishes the scope even if its ActiveState is invalid. -/
def establishedAfter (previous : Bool) (r : Read) : Bool :=
  previous || r.consumedAtEntry || r.consumedBySignal ||
    (!r.stale && (match r.reply with
      | .missing => r.consumedAtAbsentCheck
      | .terminal | .badActive | .working _ => true
      | _ => false))

def decision (previous : Bool) (r : Read) : Action :=
  if r.reply == .queryRejected then .error else if r.stale then .poll else
  match r.reply with
  | .unreadable | .badActive | .queryRejected => .error
  | .missing =>
    match Pure.scopeMissing (establishedAfter previous r) r.runningNow r.requestExists r.killFailed with
    | "stop" => .stopMissing
    | "poll" => .poll
    | _ => .error
  | .terminal => .stopTerminal
  | .working zero =>
    if Pure.scopeEmpty r.terminationRequested zero r.runningNow r.requestExists then .releaseEmpty
    else if !r.killFailed then .poll
    else if Pure.scopeRequery r.directAtEntry r.directBarrier then .requeryAfterDirect else .error

def Action.stops : Action → Bool
  | .stopMissing | .stopTerminal | .releaseEmpty => true
  | _ => false

/-- Describes the evidence independently of the action labels. The two
    request-path checks in absentUnit can observe different filesystem states. -/
def evidence (previous : Bool) (r : Read) : Bool :=
  !r.stale && (match r.reply with
    | .terminal => true
    | .missing => previous || r.consumedAtEntry || r.consumedBySignal || r.consumedAtAbsentCheck ||
        (!r.runningNow && r.requestExists)
    | .working zero => r.terminationRequested && zero && (!r.runningNow || !r.requestExists)
    | _ => false)

theorem stop_iff_manager_evidence (previous : Bool) (r : Read) :
    (decision previous r).stops = true ↔ evidence previous r = true := by
  obtain ⟨⟨stale, entry, sig, absence, direct, running, exists_, term, failed, barrier⟩, reply⟩ := r
  cases reply <;> cases stale <;>
    simp [decision, Action.stops, evidence, Pure.scopeMissing, Pure.scopeEmpty, Pure.scopeRequery,
      establishedAfter] <;> split_ifs <;> simp_all

theorem stale_reply_cannot_confirm (previous : Bool) (r : Read) (stale : r.stale = true) :
    (decision previous r).stops = false := by
  cases h : (decision previous r).stops with
  | false => rfl
  | true => have := (stop_iff_manager_evidence previous r).mp h; simp [evidence, stale] at this

theorem zero_before_termination (previous : Bool) (r : Read)
    (reply : r.reply = .working true) (term : r.terminationRequested = false) :
    (decision previous r).stops = false := by
  cases h : (decision previous r).stops with
  | false => rfl
  | true => have := (stop_iff_manager_evidence previous r).mp h; simp [evidence, reply, term] at this

theorem direct_barrier_requires_new_query (previous : Bool) (r : Read) (zero : Bool)
    (fresh : r.stale = false) (reply : r.reply = .working zero)
    (stillActive : Pure.scopeEmpty r.terminationRequested zero r.runningNow r.requestExists = false)
    (failed : r.killFailed = true) (wasRunning : r.directAtEntry = true) (barrier : r.directBarrier = true) :
    decision previous r = .requeryAfterDirect := by
  simp [decision, fresh, reply, stillActive, failed, wasRunning, barrier, Pure.scopeRequery]

inductive Input where
  | host (e : Event)
  | signalCheck (consumed : Bool)
  | read (packet : Packet) (facts : Facts)
  deriving DecidableEq, Repr

/-- Journal the pre-query establishment state used by each decision. -/
def annotate : Bool → List Input → List (Bool × Input)
  | _, [] => []
  | s, .host e :: rest => (s, .host e) :: annotate s rest
  | s, .signalCheck c :: rest => (s, .signalCheck c) :: annotate (s || c) rest
  | s, .read packet facts :: rest =>
    (s, .read packet facts) :: annotate (establishedAfter s (packet.read facts)) rest

def bindingEvent : Bool × Input → Option Event
  | (_, .host .ownerOK) | (_, .host .ownerError) => none
  | (_, .host e) => some e
  | (_, .signalCheck _) => none
  | (s, .read packet facts) =>
    let a := decision s (packet.read facts)
    if a.stops then some .ownerOK else if a == .error then some .ownerError else none

/-- For every prefix of completed query/host callbacks, automatic removal
    has a witness at a particular query with its reconstructed establishment state. -/
theorem removed_has_scope_read (trace : List Input)
    (removed : (run true {} ((annotate false trace).filterMap bindingEvent)).release = .removed) :
    ∃ s packet facts, (s, Input.read packet facts) ∈ annotate false trace ∧ evidence s (packet.read facts) = true := by
  have occurred := removal_has_owner_callback true _ removed
  obtain ⟨⟨s, i⟩, hin, h⟩ := List.mem_filterMap.mp occurred
  cases i with
  | host e => cases e <;> simp [bindingEvent] at h
  | signalCheck _ => simp [bindingEvent] at h
  | read packet facts =>
    refine ⟨s, packet, facts, hin, (stop_iff_manager_evidence s (packet.read facts)).mp ?_⟩
    cases hs : (decision s (packet.read facts)).stops <;> simp_all [bindingEvent]

end HarnessSecurity.SystemdScope
