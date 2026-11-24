import Model.Protocols
import Model.Cards
import Model.Types

namespace Model

/-- Runtime entries, authenticated gateway replies and observations delivered
    by providers or UI clients. The session admits these according to their
    source: a running body can acquire a reservation, while a client can still
    receive a durable result after the body has stopped. -/
inductive SurfaceOp
  | guard (denied : Bool)
  | snapshot (take : Bool)
  | registry (name : ToolName) (generation : Option Nat)
  | review (op : SwitchAction)
  | registration (op : RegistrationOp)
  | reviewResult (op : DispatchOp)
  | panel (op : PanelOp)
  | stream (op : BufferEvent)
  | text (chunk : String)
  | jobStarted (id : JobId)
  | job (id : JobId) (op : FollowOp)
  | page (edge : PageEdge) (first : Nat) (rows : List LoggedCall)
  | durableRow (owner : SessionId) (seq : Nat) (text : String)
  | openJournal (owner : SessionId) (next : Nat)
  /-- Headers from a historical page after the client accepts its range. -/
  | declarationPage (rows : List LoggedCall)
  | startPage (rows : List LoggedCall)
  | durableResult (row : LoggedResult)
  | downloadChunk (chunk : List UInt8)
  | journalBytes (chunk : List UInt8)
  | callback (label : String)
  | deadline
  | reservation (op : ReservationOp)
  | grantLevel (op : GateEvent Nat)
  | bodyIdentity (actual : ToolExecutionIdentity) (parent : Option Nat) (root : ToolCallId)
  | peerReply (peer : String) (event : ApprovalId) (owner allowed : Bool)
  | ptcEnter (callId : ToolCallId) (name : String) (token : Nat)
  | disconnected | reconnected

/-- The caller supplies the policy and gateway peer for this occurrence. -/
structure CallPolicy where
  levels : List Nat := [0,1]
  capacity : Nat := 1
  byteLimit : Nat := 65536
  issuingPeer : String := "owner"

structure CallSurface where
  guards : List Bool := []
  snapshot : Bool × Bool := (false,false)
  definitions : ToolName → Option Nat := fun _ => none
  captured : Option (ToolName → Option Nat) := none
  review : WatchedCall := {}
  registration : Bool × Nat := registration.init
  dispatch : DispatchPhase := .review
  panel : Bool × GatePhase := approvalWindow.init
  stream : StreamBuffer := {}
  output : Bool × List String := liveOutput.init
  jobs : JobId → Option (Bool × List String) := fun _ => none
  declarations : List LoggedCall := []
  starts : List LoggedCall := []
  cursors : SessionId → Nat × Bool := fun _ => (0,false)
  pages : Nat × Nat := (0,0)
  bytes : Nat := 0
  downloadSize : Nat := 0
  callbacks : Bool × List String := liveOutput.init
  savedResult : Option LoggedResult := none
  policy : CallPolicy := {}
  consent : ConsentGate Nat := .waiting policy.levels
  reservations : List (Nat × Nat) := []
  identity : Option (ToolExecutionIdentity × Option Nat × ToolCallId) := none
  peerReceipts : List (String × ApprovalId) := []
  tokens : List Nat := []

def surfaceStep (s : CallSurface) : SurfaceOp → CallSurface
  | .guard d => {s with guards := s.guards ++ [d]}
  | .snapshot take => {s with
      snapshot := snapshotLifetime.step s.snapshot take
      captured := if take then some s.definitions else none}
  | .registry name ver => {s with definitions := putAt s.definitions name ver}
  | .review op => {s with review := watchedStep s.review op}
  | .registration op => {s with registration := Model.registration.step s.registration op}
  | .reviewResult op => {s with dispatch := (reviewedDispatch true).step s.dispatch op}
  | .panel op => {s with panel := approvalWindow.step s.panel op}
  | .stream op => {s with stream := streamBuffer.step s.stream op}
  | .text x => {s with output := liveOutput.step s.output (.write x)}
  | .jobStarted id => {s with jobs := putAt s.jobs id ((s.jobs id).or (some (true,[])))}
  | .job id op => {s with jobs := putAt s.jobs id ((followBuffer none).step (s.jobs id) op)}
  | .page edge n rows => {s with pages := (windowBounds (0,0)).step s.pages ⟨edge,n,rows.length⟩}
  | .declarationPage rows => {s with declarations := rows ++ s.declarations}
  | .startPage rows => {s with starts := rows ++ s.starts}
  | .openJournal owner n => {s with cursors := putAt s.cursors owner (n,false)}
  | .durableRow owner n _ =>
    let next := (journalCursor owner).step (owner,s.cursors owner) (.row owner n)
    {s with cursors := putAt s.cursors owner next.2}
  | .durableResult r => {s with savedResult := s.savedResult.or (some r)}
  | .downloadChunk bs => {s with downloadSize := s.downloadSize + bs.length}
  | .journalBytes bs => {s with bytes := s.bytes + bs.length}
  | .callback x => {s with callbacks := liveOutput.step s.callbacks (.write x)}
  | .deadline => {s with callbacks := liveOutput.step s.callbacks .stop}
  | .reservation op => {s with reservations := (reservationBook s.policy.capacity s.policy.byteLimit).step s.reservations op}
  | .grantLevel op => {s with consent := (orderedConsent s.policy.levels).step s.consent op}
  | .bodyIdentity actual parent root => {s with identity := some (actual,parent,root)}
  | .peerReply peer id owner allowed => if owner && allowed then {s with peerReceipts := (peer,id) :: s.peerReceipts} else s
  | .ptcEnter _ _ token => {s with tokens := token :: s.tokens}
  | .disconnected => {s with panel := approvalWindow.step s.panel (.connection false)}
  | .reconnected => {s with panel := approvalWindow.step s.panel (.connection true)}

def closeSurface (s : CallSurface) : CallSurface :=
  {s with
    consent := .denied, reservations := [], tokens := []
    output := liveOutput.step s.output .stop
    callbacks := liveOutput.step s.callbacks .stop
    dispatch := if s.dispatch = .executed then .executed else .closed
    stream := streamBuffer.step s.stream .stop}

def restartSurface (s : CallSurface) : CallSurface :=
  {s with
    consent := .denied, tokens := [], jobs := fun _ => none, captured := none, snapshot := (false,false)
    callbacks := (false,s.callbacks.2), output := (false,s.output.2), reservations := []}

end Model
