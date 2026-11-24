import Model.FullSession
import Model.JournalSystem

namespace Model

/-- Decode a real event into the original unit alphabet. Some encoders discard
    information, so inversion promises the same encoded event, not the same input. -/
structure ProtocolDecoder (encode : ε → SessionOp) where
  read : SessionOp → Option ε
  sound : ∀ e x, read e = some x → encode x = e
  covers : ∀ x, (read (encode x)).isSome = true

abbrev DecoderFor {m : Smh.Machine α δ} {s : SessionState} {enc : ε → SessionOp}
    (_ : Smh.Refinement (sessionProtocol s enc) m) := ProtocolDecoder enc

abbrev LiveDecoderFor {m : Smh.Machine α δ} {k : CardOccurrence} {p : CallPolicy} {enc : ε → SurfaceOp}
    (_ : Smh.Refinement (inFlightProtocol k p enc) m) := ProtocolDecoder (fun x => .signal k (enc x))

private def advanceUnit (unit : Smh.Machine α δ) (state : α) : Option δ → α
  | some event => unit.step state event
  | none => state

/-- On a decoded event the unit advances its own prior state. On an external
    event its value is synchronized from the reduced domain (e.g. restart).
    The full SessionState is never stored by this machine. -/
def protocolExecution (slice : SessionSlice σ) {unit : Smh.Machine α δ} {init : SessionState}
    {encode : ε → SessionOp} (r : Smh.Refinement (sessionProtocol init encode) unit)
    (decoder : ProtocolDecoder encode) : Smh.Machine (σ × α) SessionOp where
  init := (slice.machine.init,r.state sessionMachine.init)
  step st e :=
    let next := slice.machine.step st.1 e
    (next,match decoder.read e with
      | some x => advanceUnit unit st.2 (r.event x)
      | none => r.state (slice.representative next))

theorem SessionSlice.next (v : SessionSlice σ) (s : SessionState) (e : SessionOp) :
    v.projection.state (sessionStep s e) = v.machine.step (v.projection.state s) e := by
  simpa only [v.allEvents,sessionMachine] using v.projection.step s e

def protocolExecutionProjection (slice : SessionSlice σ) {unit : Smh.Machine α δ} {init : SessionState}
    {encode : ε → SessionOp} (r : Smh.Refinement (sessionProtocol init encode) unit)
    (tr : slice.Tracks r.state) (decoder : ProtocolDecoder encode) :
    Smh.Refinement sessionMachine (protocolExecution slice r decoder) where
  state s := (slice.projection.state s,r.state s)
  event := some
  init := Prod.ext slice.projection.init rfl
  step s e := by
    apply Prod.ext (slice.next s e)
    change r.state (sessionStep s e) = ((protocolExecution slice r decoder).step (_,_) e).2
    cases h : decoder.read e with
    | none => simpa [protocolExecution,h,sessionMachine,Smh.Machine.runFrom] using tr s [e]
    | some x =>
      have eqn := r.step s x
      change r.state (sessionStep s (encode x)) = _ at eqn
      rw [decoder.sound e x h] at eqn
      cases ev : r.event x <;> simpa [protocolExecution,h,advanceUnit,ev] using eqn

/-- A live-only protocol has an explicitly absent state before declaration
    and after retirement. A decoded surface signal preserves slot liveness. -/
def liveExecution (k : CardOccurrence) (slice : SessionSlice σ) {unit : Smh.Machine α δ}
    {p : CallPolicy} {encode : ε → SurfaceOp}
    (r : Smh.Refinement (inFlightProtocol k p encode) unit)
    (decoder : ProtocolDecoder (fun x => .signal k (encode x))) : Smh.Machine (σ × Option α) SessionOp where
  init := (slice.machine.init,none)
  step st e :=
    let next := slice.machine.step st.1 e
    (next,match decoder.read e with
      | some x => st.2.map fun current => advanceUnit unit current (r.event x)
      | none => whenLive k r.state (slice.representative next))

def liveExecutionProjection (k : CardOccurrence) (slice : SessionSlice σ) {unit : Smh.Machine α δ}
    {p : CallPolicy} {encode : ε → SurfaceOp}
    (r : Smh.Refinement (inFlightProtocol k p encode) unit)
    (tr : slice.Tracks (whenLive k r.state)) (decoder : ProtocolDecoder (fun x => .signal k (encode x))) :
    Smh.Refinement sessionMachine (liveExecution k slice r decoder) where
  state s := (slice.projection.state s,whenLive k r.state s)
  event := some
  init := Prod.ext slice.projection.init rfl
  step s e := by
    apply Prod.ext (slice.next s e)
    change whenLive k r.state (sessionStep s e) = ((liveExecution k slice r decoder).step (_,_) e).2
    cases h : decoder.read e with
    | none => simpa [liveExecution,h,sessionMachine,Smh.Machine.runFrom] using tr s [e]
    | some x =>
      obtain rfl := (decoder.sound e x h).symm
      have unchanged : liveOccurrence (sessionStep s (.signal k (encode x))) k = liveOccurrence s k := rfl
      by_cases live : liveOccurrence s k = true
      · have eqn := r.step ⟨s,live⟩ x
        cases ev : r.event x <;> simpa only [ev,liveExecution,h,whenLive,unchanged,live,↓reduceDIte,Option.map_some,
          Option.some.injEq,advanceUnit,inFlightProtocol] using eqn
      · simp only [liveExecution,h,whenLive,unchanged,live,Bool.false_eq_true,↓reduceDIte,Option.map_none]

/-- A native unit event stream. The decoder only reads the event, so the
    target needs no directory, mirror or synchronization from session state. -/
structure SurfaceChannel (m : Smh.Machine α ε) where
  view : CallSurface → α
  signal : SurfaceOp → Option ε
  stop : Option ε := none
  restart : Option ε := none
  init : view {} = m.init
  signalStep : ∀ s op, view (surfaceStep s op) = advanceUnit m (view s) (signal op)
  rejected : ∀ s k op, acceptsSignal s k op = false → signal op = none
  onStop : ∀ s, view (closeSurface s) = advanceUnit m (view s) stop
  onRestart : ∀ s, view (restartSurface s) = advanceUnit m (view s) restart

def SurfaceChannel.project {m : Smh.Machine α ε} (ch : SurfaceChannel m) (k : CardOccurrence) :
    Smh.Refinement sessionMachine m where
  state s := ch.view (s.surfaces k)
  event
    | .signal j op => if k = j then ch.signal op else none
    | .stop j => if k = j then ch.stop else none
    | .restart => ch.restart
    | _ => none
  init := ch.init
  step s e := by
    change ch.view ((sessionStep s e).surfaces k) = _
    rw [surface_at_step]
    cases e <;> try rfl
    case restart => cases h : ch.restart <;> simpa [advanceUnit,h,surfaceChange,advanceSurface] using ch.onRestart (s.surfaces k)
    case stop j =>
      by_cases same : k = j
      · subst j; cases h : ch.stop <;> simpa [surfaceChange,advanceSurface,advanceUnit,h] using ch.onStop (s.surfaces k)
      · simp [surfaceChange,advanceSurface,same]
    case signal j op =>
      by_cases same : k = j
      · subst j; cases ok : acceptsSignal (directory s).inputs k op
        · have ignored := ch.rejected _ k op ok
          simp only [surfaceChange,decide_true,Bool.true_and,ok,Bool.false_eq_true,advanceSurface,
            ignored,↓reduceIte]
        · cases ev : ch.signal op <;> simpa only [surfaceChange,decide_true,Bool.true_and,ok,↓reduceIte,
              advanceSurface,ev,advanceUnit] using ch.signalStep (s.surfaces k) op
      · simp [surfaceChange,advanceSurface,same]

def panelChannel : SurfaceChannel approvalWindow where
  view := CallSurface.panel
  signal | .panel v => some v | .disconnected => some (.connection false) | .reconnected => some (.connection true) | _ => none
  init := rfl
  signalStep s op := by cases op <;> first | rfl | (simp only [surfaceStep,advanceUnit]; split <;> rfl)
  rejected s k op := by cases op <;> simp
  onStop _ := rfl
  onRestart _ := rfl

def reviewChannel : SurfaceChannel watchedReview where
  view := CallSurface.review
  signal | .review v => some v | _ => none
  init := rfl
  signalStep s op := by cases op <;> first | rfl | (simp only [surfaceStep,advanceUnit]; split <;> rfl)
  rejected s k op := by cases op <;> simp
  onStop _ := rfl
  onRestart _ := rfl

def registrationsChannel : SurfaceChannel registration where
  view := CallSurface.registration
  signal | .registration v => some v | _ => none
  init := rfl
  signalStep s op := by cases op <;> first | rfl | (simp only [surfaceStep,advanceUnit]; split <;> rfl)
  rejected s k op := by cases op <;> simp
  onStop _ := rfl
  onRestart _ := rfl

def attemptChannel : SurfaceChannel streamBuffer where
  view := CallSurface.stream
  signal | .stream v => some v | _ => none
  stop := some .stop
  init := rfl
  signalStep s op := by cases op <;> first | rfl | (simp only [surfaceStep,advanceUnit]; split <;> rfl)
  rejected s k op := by cases op <;> simp
  onStop _ := rfl
  onRestart _ := rfl

def journalBytesChannel : SurfaceChannel byteCursor where
  view := CallSurface.bytes
  signal | .journalBytes bs => some bs.length | _ => none
  init := rfl
  signalStep s op := by cases op <;> first | rfl | (simp only [surfaceStep,advanceUnit]; split <;> rfl)
  rejected s k op := by cases op <;> simp
  onStop _ := rfl
  onRestart _ := rfl

def responseBytesChannel : SurfaceChannel byteCursor where
  view := CallSurface.downloadSize
  signal | .downloadChunk bs => some bs.length | _ => none
  init := rfl
  signalStep s op := by cases op <;> first | rfl | (simp only [surfaceStep,advanceUnit]; split <;> rfl)
  rejected s k op := by cases op <;> simp
  onStop _ := rfl
  onRestart _ := rfl

def pageBoundsChannel : SurfaceChannel (windowBounds (0,0)) where
  view := CallSurface.pages
  signal | .page edge first rows => some ⟨edge,first,rows.length⟩ | _ => none
  init := rfl
  signalStep s op := by cases op <;> first | rfl | (simp only [surfaceStep,advanceUnit]; split <;> rfl)
  rejected s k op := by cases op <;> simp
  onStop _ := rfl
  onRestart _ := rfl

def claimInputs : Smh.Refinement (sessionProtocol {} SessionOp.claim)
    (inboxClaims ([] : List PromptIdentity) []) where
  state s := (queuedAt s.prompts true,queuedAt s.prompts false)
  event := some
  init := rfl
  step s t := Prod.ext (claim_queues s.prompts t).1 (claim_queues s.prompts t).2

def claimDecoder : ProtocolDecoder SessionOp.claim where
  read | .claim t => some t | _ => none
  sound := by intro e t h; split at h <;> simp_all
  covers _ := rfl

/-- An independent reducer for the callback list alone cannot handle the full
    event alphabet. Before a declaration the list equals the new call's list,
    but the very same callback must produce different successor states. -/
theorem callback_needs_registration (k : CardOccurrence) :
    ¬ ∃ update : (Bool × List String) → SessionOp → Bool × List String,
      ∀ s e, ((sessionStep s e).surfaces k).callbacks = update (s.surfaces k).callbacks e := by
  rintro ⟨update,law⟩
  let event := SessionOp.signal k (.callback "sample")
  have absent := law {} event
  have live := law (sessionStep {} (.declare k ⟨"tool",""⟩)) event
  change _ = update (true,[]) event at absent live
  have conflict := absent.trans live.symm
  simp [event,sessionStep,liveOccurrence,insertRun,putAt,surfaceStep,liveOutput] at conflict

/-- Decode a session event into one live job's buffer input. Cold restart drops
    the in-memory producer, so it decodes as a crash. -/
def jobBufferDecoder (k : CardOccurrence) (job : JobId) : DecoderFor (jobBufferProjection k job) where
  read
    | .restart => some .crash
    | .signal j (.job key x) => if j = k ∧ key = job then match x with | .append v => some (.append v) | .finish => some .finish | .crash => none else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; cases x <;> simp <;> grind

end Model
