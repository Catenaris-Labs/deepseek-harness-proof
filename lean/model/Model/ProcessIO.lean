import Model.DescriptorIO
import Model.ServiceLaws


namespace Model.ProcessIO

/-- An acquired descriptor denotes an inode, whereas lookup by path consults
    the current directory entry. Generations are never recycled in this model. -/
structure FileTable where
  generation : Nat := 0
  contents : Nat → List UInt8 := fun _ => [65]
  snapshot : Option (List UInt8) := none

def FileTable.pathBytes (fs : FileTable) := fs.contents fs.generation

def FileTable.replace (fs : FileTable) (bs : List UInt8) : FileTable :=
  {fs with generation := fs.generation + 1, contents := putAt fs.contents (fs.generation + 1) bs}

def FileTable.overwrite (fs : FileTable) (bs : List UInt8) : FileTable :=
  {fs with contents := putAt fs.contents fs.generation bs}

/-- TCP is a reliable one-way stream here. A write queues bytes; read takes
    at most n. FIN becomes visible to the reader only after the queue drains. -/
structure Pipe where
  sent : List UInt8 := []
  received : List UInt8 := []
  pending : List UInt8 := []
  fin : Bool := false

def Pipe.write (p : Pipe) (bs : List UInt8) : Pipe :=
  if p.fin then p else {p with sent := p.sent ++ bs, pending := p.pending ++ bs}

def Pipe.read (p : Pipe) (n : Nat) : Pipe :=
  {p with received := p.received ++ p.pending.take n, pending := p.pending.drop n}

def Pipe.atEOF (p : Pipe) := p.fin && p.pending.isEmpty

structure ProcessState where
  fs : FileTable := {}
  pipe : Pipe := {}

inductive ProcessOp
  | file (e : DescriptorIO.DescriptorOp)
  | read (limit : Nat)
  deriving Lean.FromJson

def processStep (s : ProcessState) : ProcessOp → ProcessState
  | .file (.replace bs) => {s with fs := s.fs.replace bs}
  | .file (.overwrite bs) => {s with fs := s.fs.overwrite bs}
  | .file .capture => {s with fs := {s.fs with snapshot := some s.fs.pathBytes}}
  | .file .sendHeld => {s with pipe := s.pipe.write (s.fs.contents 0)}
  | .file .sendPath => {s with pipe := s.pipe.write s.fs.pathBytes}
  | .file .shutdown => {s with pipe := {s.pipe with fin := true}}
  | .read n => {s with pipe := s.pipe.read n}

def process : Smh.Machine ProcessState ProcessOp := ⟨{},processStep⟩

/-- At the earlier driver's barriers every write has drained. Between barriers
    the coarse stream is the accepted send history, not the peer's read history. -/
def synchronized (s : ProcessState) : DescriptorIO.State :=
  ⟨s.fs.contents 0,s.fs.pathBytes,decide (s.fs.generation = 0),s.fs.snapshot,s.pipe.sent,s.pipe.fin⟩

/-- Deployment of one file-serving process. An authorized command writes the
    selected regular file in place. A successful proxy forward to this peer
    sends the held file on the established stream. Other commands still run in
    the session. External replacement and peer reads have their own clocks. -/
structure FileServerProcess where
  call : CardOccurrence
  root : String
  relative : String
  peer : SocketEndpoint String

inductive BoundaryOp
  | host (op : SessionOp)
  | replaceFile (bytes : List UInt8)
  | copyResponse
  | readPeer (limit : Nat)
  | halfClose

def issued (d : FileServerProcess) (s : SessionState) : BoundaryOp → Option ProcessOp
  | .host (.commandWrite k a root path bytes) =>
    if k = d.call ∧ root = d.root ∧ path = d.relative ∧ permittedWrite s k a root path = true
    then some (.file (.overwrite bytes)) else none
  | .host (.service (.connect k ep resource)) =>
    if k = d.call ∧ (networkForward s k ep resource).services.forwarded =
        s.services.forwarded ++ [(k,d.peer)] then some (.file .sendHeld) else none
  | .host _ => none
  | .replaceFile bs => some (.file (.replace bs))
  | .copyResponse => some (.file .capture)
  | .readPeer n => some (.read n)
  | .halfClose => some (.file .shutdown)

def atBoundary (d : FileServerProcess) : Smh.Machine (SessionState × ProcessState) BoundaryOp where
  init := ({},{})
  step st op :=
    (match op with | .host e => sessionStep st.1 e | _ => st.1,
     match issued d st.1 op with | none => st.2 | some e => processStep st.2 e)

/-- Relate the stateful admission decisions to the lower-level process run on
    any interleaving. Unadmitted Host requests produce zero kernel operations. -/
def operations (d : FileServerProcess) (s : SessionState) : List BoundaryOp → List ProcessOp
  | [] => []
  | op :: rest =>
    (issued d s op).toList ++ operations d (match op with | .host e => sessionStep s e | _ => s) rest

open scoped Model.WireBytes

structure StreamObservation where
  path : List UInt8
  held : List UInt8
  captured : Option (List UInt8)
  sameInode : Bool
  sent : List UInt8
  readBytes : List UInt8
  atEOF : Bool
  deriving Lean.ToJson

def frames (ops : List ProcessOp) : List StreamObservation :=
  process.replay (fun s e =>
    let next := processStep s e
    ⟨next.fs.pathBytes,next.fs.contents 0,next.fs.snapshot,next.fs.generation == 0,
     next.pipe.sent,next.pipe.received,next.pipe.atEOF⟩) ops

/-- Evidence independent of the state-machine code: command entry requires
    all three successful milestones, in order, somewhere in the input. -/
def requiredMilestones : LaunchStage → List LaunchOp
  | .idle | .closed => []
  | .prepare => [.begin]
  | .runner => [.begin,.prepared]
  | .command | .success => [.begin,.prepared,.started]

end Model.ProcessIO
