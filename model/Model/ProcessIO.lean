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

def synchronizedProjection : Smh.Refinement process DescriptorIO.machine where
  state := synchronized
  event | .file e => some e | .read _ => none
  init := rfl
  step s e := by
    cases e with
    | read n => rfl
    | file op =>
      cases gen : s.fs.generation <;> cases fin : s.pipe.fin <;> cases op <;> simp [gen,fin,process,processStep,synchronized,FileTable.pathBytes,FileTable.replace,
        FileTable.overwrite,Pipe.write,DescriptorIO.machine,DescriptorIO.step,DescriptorIO.append,putAt]
      all_goals rfl

def conserved (p : Pipe) : Prop := p.sent = p.received ++ p.pending

theorem conservation_step (s : ProcessState) (e : ProcessOp) (before : conserved s.pipe) :
    conserved (processStep s e).pipe := by
  cases e with
  | read n => simpa [conserved,processStep,Pipe.read,List.append_assoc] using before
  | file op => cases op <;> cases h : s.pipe.fin <;>
      simp_all [conserved,processStep,Pipe.write,List.append_assoc]

theorem bytes_conserved (s : ProcessState) (events : List ProcessOp) (before : conserved s.pipe) :
    conserved (process.runFrom s events).pipe := by
  induction events generalizing s with
  | nil => exact before
  | cons e es ih => exact ih _ (conservation_step s e before)

theorem peer_at_eof_has_all_bytes (events : List ProcessOp)
    (eof : (process.run events).pipe.atEOF = true) :
    (process.run events).pipe.received = (synchronized (process.run events)).received := by
  have h := bytes_conserved process.init events rfl
  change conserved (process.run events).pipe at h
  simp [Pipe.atEOF] at eof
  simpa [synchronized,conserved,eof.2] using h.symm

theorem inode_survives (s : ProcessState) (ino : Nat) (older : ino < s.fs.generation)
    (events : List ProcessOp) :
    ino < (process.runFrom s events).fs.generation ∧
      (process.runFrom s events).fs.contents ino = s.fs.contents ino := by
  induction events generalizing s with
  | nil => exact ⟨older,rfl⟩
  | cons e es ih =>
    have next : ino < (processStep s e).fs.generation ∧ (processStep s e).fs.contents ino = s.fs.contents ino := by
      cases e with
      | read n => exact ⟨older,rfl⟩
      | file op => cases op <;> simp_all [processStep,FileTable.replace,FileTable.overwrite,putAt,
                                          Nat.ne_of_lt older, Nat.ne_of_lt (Nat.lt_succ_of_lt older)] <;> omega
    exact ⟨(ih _ next.1).1,(ih _ next.1).2.trans next.2⟩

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

def hostProjection (d : FileServerProcess) : Smh.Refinement (atBoundary d) sessionMachine where
  state := Prod.fst
  event | .host e => some e | _ => none
  init := rfl
  step s e := by cases e <;> rfl

theorem write_issued_iff (d : FileServerProcess) (s : SessionState) (k : CardOccurrence) (a : ApprovalId)
    (root path : String) (bs : List UInt8) :
    (issued d s (.host (.commandWrite k a root path bs))).isSome = true ↔
    k = d.call ∧ root = d.root ∧ path = d.relative ∧ permittedWrite s k a root path = true := by
  simp only [issued]; split <;> rename_i h <;> simp only [h,Option.isSome_some,Option.isSome_none,Bool.false_eq_true] <;> grind

theorem send_issued_iff (d : FileServerProcess) (s : SessionState) (k : CardOccurrence)
    (ep : SocketEndpoint String) (resource : String) :
    (issued d s (.host (.service (.connect k ep resource)))).isSome = true ↔
      k = d.call ∧ liveOccurrence s k = true ∧ s.services.launch k = .command ∧
      permitsEndpoint s.services.ports ep.address true ep.port = true ∧
      ∃ r, s.services.route = some r ∧ ep = r.proxy ∧ resource = r.resource ∧ d.peer = r.destination := by
  rw [← forwarded_iff]; simp only [issued]; split <;> rename_i h <;> simp only [h,Option.isSome_some,Option.isSome_none,Bool.false_eq_true] <;> grind

/-- Relate the stateful admission decisions to the lower-level process run on
    any interleaving. Unadmitted Host requests produce zero kernel operations. -/
def operations (d : FileServerProcess) (s : SessionState) : List BoundaryOp → List ProcessOp
  | [] => []
  | op :: rest =>
    (issued d s op).toList ++ operations d (match op with | .host e => sessionStep s e | _ => s) rest

theorem process_after_boundary (d : FileServerProcess) (s : SessionState) (os : ProcessState) (xs : List BoundaryOp) :
    ((atBoundary d).runFrom (s,os) xs).2 = process.runFrom os (operations d s xs) := by
  induction xs generalizing s os with
  | nil => rfl
  | cons e es ih =>
    simp only [Smh.Machine.runFrom,List.foldl_cons,operations,List.foldl_append]
    change ((atBoundary d).runFrom ((atBoundary d).step (s,os) e) es).2 = _
    simp only [atBoundary] at *
    rw [ih]
    cases h : issued d s e <;> rfl

theorem boundary_conserves_bytes (d : FileServerProcess) (events : List BoundaryOp) :
    conserved ((atBoundary d).run events).2.pipe := by
  change conserved (((atBoundary d).runFrom ({},{}) events).2.pipe)
  rw [process_after_boundary]
  apply bytes_conserved
  rfl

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

private theorem advance_milestones (p : LaunchStage) (e : LaunchOp) (history : List LaunchOp)
    (h : (requiredMilestones p).Sublist history) :
    (requiredMilestones ((launchStages false).step p e)).Sublist (history ++ [e]) := by
  cases p <;> cases e <;> first
    | exact List.nil_sublist _
    | exact h.trans (List.sublist_append_left ..)
    | exact h.append_right [_]

private theorem milestones_from (p : LaunchStage) (history rest : List LaunchOp)
    (h : (requiredMilestones p).Sublist history) :
    (requiredMilestones ((launchStages false).runFrom p rest)).Sublist (history ++ rest) := by
  induction rest generalizing p history with
  | nil => simpa [Smh.Machine.runFrom] using h
  | cons e es ih =>
    simpa only [List.append_assoc,List.singleton_append,Smh.Machine.runFrom,List.foldl_cons] using
      ih _ (history ++ [e]) (advance_milestones p e history h)

theorem restricted_launch_requires_order (events : List LaunchOp) :
    (requiredMilestones ((launchStages false).run events)).Sublist events :=
  milestones_from .idle [] events (List.Sublist.refl [])

end Model.ProcessIO
