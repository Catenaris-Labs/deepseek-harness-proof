import Model.ProcessIO
import Model.DescriptorIO
import Model.Proofs.DescriptorIO
import Model.ServiceLaws
import Model.Proofs.ServiceLaws

namespace Model.ProcessIO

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
