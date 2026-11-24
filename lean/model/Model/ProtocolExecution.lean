import Model.FullSession
import Model.JournalSystem


namespace Model

/-- Decode a real event into the original unit alphabet. Some encoders discard
    information, so inversion promises the same encoded event, not the same input. -/
structure ProtocolDecoder (encode : ε → SessionOp) where
  read : SessionOp → Option ε
  sound : ∀ e x, read e = some x → encode x = e
  covers : ∀ x, (read (encode x)).isSome = true

def advanceUnit (unit : Smh.Machine α δ) (state : α) : Option δ → α
  | some event => unit.step state event
  | none => state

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

def claimDecoder : ProtocolDecoder SessionOp.claim where
  read | .claim t => some t | _ => none
  sound := by intro e t h; split at h <;> simp_all
  covers _ := rfl

end Model
