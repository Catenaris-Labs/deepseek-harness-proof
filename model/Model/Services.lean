import Model.Protocols
import Model.Cards
import Model.Types

namespace Model

/-- Selected deployment for a restricted command. The proxy owns its destination. -/
structure NetworkRoute where
  proxy : SocketEndpoint String
  resource : String
  destination : SocketEndpoint String

inductive Backend | localDisk | helper deriving DecidableEq
structure FileRef where
  backend : Backend
  path : String
  deriving DecidableEq

structure Download where
  source : FileRef
  bytes : List UInt8
  deriving DecidableEq

inductive OpenReply | forbidden | missing | tooLarge | redirect (version : String)
  | content (snapshot : Download)
  deriving DecidableEq

abbrev Reader := SessionPrincipal String

structure Services where
  writeGrants : List (Nat × String) := []
  rootsAtLaunch : CardOccurrence → List String := fun _ => []
  launch : CardOccurrence → LaunchStage := fun _ => .idle
  route : Option NetworkRoute := none
  ports : List Nat := []
  forwarded : List (CardOccurrence × SocketEndpoint String) := []
  files : FileRef → Option (List UInt8) := fun _ => none
  manifest : List FileRef := []
  readers : String → Bool := fun _ => false
  helperOnline : Bool := false
  transfers : Nat → Option Download := fun _ => none
  offers : CardOccurrence → Option FileRef := fun _ => none
  received : CardOccurrence → Bool := fun _ => false
  lastOpen : Option OpenReply := none

def sourceBytes (s : Services) (ref : FileRef) :=
  if ref.backend = .helper && !s.helperOnline then none else s.files ref

def openDelivery (s : Services) (reader : Reader) (slot limit : Nat)
    (version : Option String) (digest : List UInt8 → String) : OpenReply := Id.run do
  if let .viewer peer := reader then
    if !s.readers peer then return .forbidden
  let some ref := s.manifest[slot]? | return .missing
  let some bytes := sourceBytes s ref | return .missing
  if limit < bytes.length then return .tooLarge
  if version != some (digest bytes) then return .redirect (digest bytes)
  return .content ⟨ref,bytes⟩

def proxyDestination (r : NetworkRoute) (socket : SocketEndpoint String) (path : String) :=
  if socket = r.proxy ∧ path = r.resource then some r.destination else none

def permitsEndpoint (ports : List Nat) (address : String) (tcp : Bool) (port : Nat) :=
  decide (address = "loopback" ∧ tcp = true ∧ 0 < port ∧ port ≤ 65535 ∧ port ∈ ports)

inductive ServiceOp
  | pathGrant (handle : Nat) (root : String) (allow : Bool)
  | launch (k : CardOccurrence) (op : LaunchOp)
  | policy (ports : List Nat) (route : Option NetworkRoute)
  | connect (k : CardOccurrence) (socket : SocketEndpoint String) (path : String)
  | store (ref : FileRef) (bytes : Option (List UInt8))
  | publish (ref : FileRef)
  | grant (peer : String) (allow : Bool)
  | link (online : Bool)
  | offer (k : CardOccurrence) (slot : Nat)
  | receipt (k : CardOccurrence) (actual : FileRef)
  /-- Concurrent requests receive distinct transfer handles from the file service. -/
  | openFile (reader : Reader) (slot handle limit : Nat) (version : Option String) (digest : List UInt8 → String)

def stopService (s : Services) (k : CardOccurrence) : Services :=
  {s with launch := putAt s.launch k ((launchStages false).step (s.launch k) .cancel)}

def restartServices (s : Services) : Services :=
  {s with rootsAtLaunch := fun _ => [], launch := fun _ => .idle, transfers := fun _ => none, helperOnline := false, lastOpen := none}

def serviceStep (live : CardOccurrence → Bool) (s : Services) : ServiceOp → Services
  | .pathGrant handle root allow =>
    let others := s.writeGrants.filter (fun g => g.1 != handle)
    {s with writeGrants := if allow then (handle,root) :: others else others}
  | .policy ports route => {s with ports,route}
  | .launch k op => if live k then
      {s with
        launch := putAt s.launch k ((launchStages false).step (s.launch k) op)
        rootsAtLaunch := match s.launch k,op with
          | .idle,.begin => putAt s.rootsAtLaunch k (s.writeGrants.map Prod.snd)
          | _,_ => s.rootsAtLaunch} else s
  | .connect k socket path => Id.run do
    if !live k || s.launch k != .command || !permitsEndpoint s.ports socket.address true socket.port then return s
    let some route := s.route | return s
    let some target := proxyDestination route socket path | return s
    return {s with forwarded := s.forwarded ++ [(k,target)]}
  | .store ref bytes => {s with files := putAt s.files ref bytes}
  | .publish ref => {s with manifest := s.manifest ++ [ref]}
  | .grant peer allow => {s with readers := putAt s.readers peer allow}
  | .link online => {s with helperOnline := online}
  | .offer k slot => {s with offers := putAt s.offers k ((s.offers k).or s.manifest[slot]?)}
  | .receipt k actual => {s with
      received := putAt s.received k (s.received k || decide (s.offers k = some actual))}
  | .openFile reader slot handle limit version digest =>
    let reply := openDelivery s reader slot limit version digest
    {s with lastOpen := some reply, transfers := match reply with
      | .content snapshot => putAt s.transfers handle (some snapshot)
      | _ => s.transfers}

end Model
