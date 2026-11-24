import Model.Core

namespace Model

/-- Projection for a single request's durable receipt, independent of delivery state. -/
def receiptIndex : Smh.Machine Bool Bool where
  init := false
  step recorded valid := recorded || valid

inductive GatePhase | idle | pending | allowed | rejected | executed deriving DecidableEq
inductive PanelOp | ask | reply (allow : Bool) | dispatch | connection (online : Bool)

/-- The selected call's eligibility across browser disconnects and other calls. -/
def approvalWindow : Smh.Machine (Bool × GatePhase) PanelOp where
  init := (true,.idle)
  step s e := match e, s with
    | .connection live, (_,p) => (live,p)
    | .ask, (live,.idle) => (live,.pending)
    | .reply allow, (true,.pending) => (true,if allow then .allowed else .rejected)
    | .dispatch, (live,.allowed) => (live,.executed)
    | _, other => other

/-- Incremental head selection for a paged result. A prepended page precedes
    all loaded declarations, and only an eligible declaration can displace the head. -/
def pageHead (eligible : α → Bool) : Smh.Machine (Option α) (List α) where
  init := none
  step head page := (page.find? eligible).or head

/-- A versioned review registration. Unload does not rewind the generation. -/
inductive RegistrationOp | enable | unload
def registration : Smh.Machine (Bool × Nat) RegistrationOp where
  init := (true,0)
  step s
    | .enable => (true,s.2 + 1)
    | .unload => (false,s.2)

inductive DispatchPhase | review | human | ready | closed | executed deriving DecidableEq
inductive DispatchOp | allowReview | denyReview | failReview | human (allow : Bool) | dispatch

def reviewedDispatch (manual : Bool) : Smh.Machine DispatchPhase DispatchOp where
  init := .review
  step p e := match p,e with
    | .review,.allowReview => .ready
    | .review,.denyReview => if manual then .human else .closed
    | .review,.failReview => .closed
    | .human,.human true => .ready
    | .human,.human false => .closed
    | .ready,.dispatch => .executed
    | _,_ => p

/-- Records visible to one subscriber arrive in journal order. -/
def historyFeed (initial : List α := []) : Smh.Machine (List α) α :=
  ⟨initial, fun rows row => rows ++ [row]⟩

inductive FollowOp | append (text : String) | finish | crash
/-- A live output ring accepts producer writes until settlement; restart drops
    the ring even if a durable job settlement exists. -/
def jobChunk (text : String) : List String := if text = "" then [] else [text]

def followBuffer (initial : Option (Bool × List String)) :
    Smh.Machine (Option (Bool × List String)) FollowOp where
  init := initial
  step state e := match state, e with
    | _, .crash => none
    | some (true, xs), .append x => some (true, xs ++ jobChunk x)
    | some (_, xs), .finish => some (false, xs)
    | _, _ => state

inductive PageEdge | older | live deriving DecidableEq
structure PageSpan where
  edge : PageEdge
  first : Nat
  size : Nat

/-- Half-open sequence interval for a contiguous published window. -/
def windowBounds (initial : Nat × Nat) : Smh.Machine (Nat × Nat) PageSpan where
  init := initial
  step bounds p := match p.edge with
    | .older => if p.first + p.size = bounds.1 then (p.first,bounds.2) else bounds
    | .live => if p.first = bounds.2 then (bounds.1,bounds.2 + p.size) else bounds

/-- Ordered replies. An early or repeated reply cannot supply consent on a
    different level. Denial discards the remaining route permanently. -/
inductive ConsentGate (κ : Type) | waiting (remaining : List κ) | denied | performed
  deriving DecidableEq
inductive GateEvent (κ : Type) | answer (key : κ) (allow : Bool) | perform
def orderedConsent [DecidableEq κ] (keys : List κ) : Smh.Machine (ConsentGate κ) (GateEvent κ) where
  init := .waiting keys
  step s e := match s,e with
    | .waiting (k :: rest), .answer id allow =>
      if id = k then (if allow then .waiting rest else .denied) else s
    | .waiting [], .perform => .performed
    | _,_ => s

/-- Applied when the deployment demands consent at every node of a PTC path.
    Early child replies, duplicate replies and irrelevant keys are all valid inputs. -/
theorem ordered_grants_enable_write [DecidableEq κ] (keys : List κ) :
    (orderedConsent keys).run (keys.map (fun key => .answer key true) ++ [.perform]) = .performed := by
  induction keys with
  | nil => rfl
  | cons k rest ih =>
    simpa [orderedConsent,Smh.Machine.run,Smh.Machine.runFrom] using ih

theorem missing_level_blocks_write [DecidableEq κ] (keys : List κ) (needed : κ)
    (required : needed ∈ keys) (events : List (GateEvent κ))
    (missing : GateEvent.answer needed true ∉ events) :
    (orderedConsent keys).run events ≠ .performed := by
  let safe : ConsentGate κ → Prop
    | .waiting rest => needed ∈ rest
    | .denied => True
    | .performed => False
  have preserve (s : ConsentGate κ) (h : safe s) (es : List (GateEvent κ))
      (absent : GateEvent.answer needed true ∉ es) : safe ((orderedConsent keys).runFrom s es) := by
    induction es generalizing s with
    | nil => exact h
    | cons e tail ih =>
      apply ih
      · cases s with
        | denied => cases e <;> trivial
        | performed => exact False.elim h
        | waiting rest =>
          cases rest with
          | nil => simp [safe] at h
          | cons k ks =>
            cases e with
            | perform => exact h
            | answer name allow =>
              cases allow <;> by_cases same : name = k <;>
                simp_all [safe,orderedConsent]
      · exact fun inside => absent (List.mem_cons_of_mem _ inside)
  have reached := preserve (.waiting keys) required events missing
  intro done
  change safe ((orderedConsent keys).run events) at reached
  rw [done] at reached
  exact reached

/-- A decision outlives the transport or turn that delivered it. -/
def firstDecision (initial : Option α := none) : Smh.Machine (Option α) α :=
  ⟨initial, fun recorded choice => recorded.or (some choice)⟩

/-- Preserve output until stop. Once closed, late fragments have no effect. -/
inductive OutputOp | write (text : String) | stop
def liveOutput : Smh.Machine (Bool × List String) OutputOp where
  init := (true,[])
  step s e := match e with
    | .write x => if s.1 then (true,s.2 ++ [x]) else s
    | .stop => (false,s.2)

/-- Rejecting a journal prefix makes later turn records unreadable too. -/
def checkedJournal (initial : σ) (readTurn : σ → α → Option σ) : Smh.Machine (Option σ) α :=
  ⟨some initial, fun previous turn => previous.bind fun state => readTurn state turn⟩

inductive BufferPhase | open | backoff | ready | closed deriving DecidableEq
structure StreamBuffer where
  phase : BufferPhase := .open
  pending : List ToolCallId := []
  batch : List ToolCallId := []
  executed : List ToolCallId := []
inductive BufferEvent | propose (k : ToolCallId) (complete : Bool) | commit | run | fail (retry : Bool)
  | retry | stop | truncate

def streamBuffer : Smh.Machine StreamBuffer BufferEvent where
  init := {}
  step s e := match s.phase,e with
    | .open,.propose k true => {s with pending := s.pending ++ [k]}
    | .open,.commit => ⟨.ready,[],s.pending,s.executed⟩
    | .open,.fail retry => ⟨if retry then .backoff else .closed,[],[],s.executed⟩
    | .open,.truncate | .open,.stop | .backoff,.stop | .ready,.stop => ⟨.closed,[],[],s.executed⟩
    | .backoff,.retry => {s with phase := .open}
    | .ready,.run => ⟨.closed,[],[],s.executed ++ s.batch⟩
    | _,_ => s

inductive CursorEvent (κ : Type) | row (owner : κ) (seq : Nat) | openAt (next : Nat)

def journalCursor [DecidableEq κ] (owner : κ) : Smh.Machine (κ × Nat × Bool) (CursorEvent κ) where
  init := (owner,0,false)
  step s e := match e with
    | .openAt n => (s.1,n,false)
    | .row k n => if k ≠ s.1 ∨ n < s.2.1 then s else
      if n = s.2.1 then (s.1,n+1,s.2.2) else (s.1,s.2.1,true)

inductive SwitchCallPhase | humanPending | reviewPending | ready | rejected | cancelled | executed
  deriving DecidableEq

inductive SwitchAction | selectAuto | beginCall (id : Nat) | human (id : Nat) (allow : Bool)
  | reviewer (id : Nat) (allow : Bool) | run (id : Nat) | stopCall (id : Nat)

structure WatchedCall where
  auto : Bool := false
  phase : Option SwitchCallPhase := none

def watchedStep (s : WatchedCall) : SwitchAction → WatchedCall
  | .selectAuto => {s with auto := true}
  | .beginCall _ => {s with phase := s.phase.or (some (if s.auto then .reviewPending else .ready))}
  | .human _ v => if s.phase = some .humanPending then {s with phase := some (if v then .ready else .rejected)} else s
  | .reviewer _ v => if s.phase = some .reviewPending then {s with phase := some (if v then .ready else .humanPending)} else s
  | .run _ => if s.phase = some .ready then {s with phase := some .executed} else s
  | .stopCall _ => {s with phase := some .cancelled}

def watchedReview : Smh.Machine WatchedCall SwitchAction := ⟨{},watchedStep⟩

/-- Incremental reducer for the first rejecting guard and its ordinal. -/
def guardScan : Smh.Machine (Nat × Option Nat) Bool where
  init := (0,none)
  step s deny := (s.1 + 1,s.2.or (if deny then some s.1 else none))

def snapshotLifetime : Smh.Machine (Bool × Bool) Bool where
  init := (false,false)
  step s take := if take then (true,false) else (s.1,s.1 || s.2)

/-- A projected assignment feed omits edits outside its selected key. -/
def currentValue (initial : α) : Smh.Machine α α := ⟨initial,fun _ next => next⟩

def addressedReceipt (initial : String × String × Bool) :
    Smh.Machine (String × String × Bool) (String × String) where
  init := initial
  step s e := (s.1,s.2.1,s.2.2 || decide ((s.1,s.2.1) = e))

def tokenLineage (initial : ToolCallId × Option Nat × Nat) :
    Smh.Machine (ToolCallId × Option Nat × Nat) Nat :=
  ⟨initial,fun s token => (s.1,some s.2.2,token)⟩

def byteCursor : Smh.Machine Nat Nat := ⟨0,Nat.add⟩

def handoffReceipt [DecidableEq α] (offered : Option α) : Smh.Machine (Option α × Bool) α where
  init := (offered,false)
  step s target := (s.1,s.2 || decide (s.1 = some target))

inductive LaunchStage | idle | prepare | runner | command | success | closed deriving DecidableEq
inductive LaunchOp | begin | prepared | preparationFailed | runnerFailed | started | exited | cancel
def launchStages (raw : Bool) : Smh.Machine LaunchStage LaunchOp where
  init := .idle
  step p e := match p,e with
    | .closed,_ | .success,_ => p
    | _,.cancel => .closed
    | .idle,.begin => if raw then .command else .prepare
    | .prepare,.prepared => .runner
    | .prepare,.preparationFailed | .runner,.runnerFailed => .closed
    | .runner,.started => .command
    | .command,.exited => .success
    | _,_ => p

inductive SourceChange (α : Type) | replace (remote : Bool) (bytes : Option α) | link (online : Bool)
def selectedSource (initial : Bool × Bool × Option α) :
    Smh.Machine (Bool × Bool × Option α) (SourceChange α) where
  init := initial
  step s e := match e with
    | .replace remote b => if remote == s.1 then (s.1,s.2.1,b) else s
    | .link online => if s.1 then (true,online,s.2.2) else s

inductive ReservationOp | enter (id bytes : Nat) | release (id : Nat)
def reservationBook (cap limit : Nat) : Smh.Machine (List (Nat × Nat)) ReservationOp where
  init := []
  step s e := match e with
    | .release id => s.filter fun r => r.1 != id
    | .enter id bytes =>
      if s.any (fun r => r.1 == id) || !decide (s.length < cap ∧ (s.map Prod.snd).sum + bytes ≤ limit)
      then s else (id,bytes) :: s

end Model
