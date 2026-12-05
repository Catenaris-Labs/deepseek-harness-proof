import UploadIndex
import SecretFile

namespace HarnessSecurity.UploadStorage
open UploadIndex SecretFile

/-- Number of returned rename syscalls in a prefix of the writer trace.
    mkdir, exclusive temp creation, retry sleeps and temp cleanup do not
    replace the directory entry read by a new index instance. -/
def renameCount (ops : List Op) : Nat :=
  ops.countP (fun op => match op with | .rename .. => true | _ => false)

def installed (h : Host) (ops : List Op) : Bool :=
  (List.range (renameCount ops)).any fun attempt => (h.reply attempt).isNone

def writer (parent target json : String) (h : Host) :=
  replaceWithModes Pure.uploadFileMode.toNat Pure.uploadDirectoryMode.toNat parent target json h

private theorem count_attempts (temp target : String) (n : Nat) :
    renameCount (renames temp target n) = n+1 := by
  have loop : ∀ indices : List Nat, renameCount (indices.flatMap fun i =>
      [Op.rename temp target,.wait (delay i)]) = indices.length := by
    intro indices
    induction indices with
    | nil => rfl
    | cons i rest ih => simpa [renameCount] using ih
  simpa [renameCount,renames] using loop (List.range n)

theorem visible_rename_iff (parent target json : String) (h : Host) (k : Nat) :
    let ops := (writer parent target json h).ops
    installed h (ops.take k) = true ↔
      let last := lastAttempt h.windows h.reply SecretFileData.tries 0
      last < renameCount (ops.take k) ∧ h.reply last = none := by
  let last := lastAttempt h.windows h.reply SecretFileData.tries 0
  have upper : renameCount (writer parent target json h).ops ≤ last+1 := by
    have counts (t : String) (n : Nat) := count_attempts t target n
    unfold renameCount at counts ⊢
    unfold last
    cases dir : h.mkdirOK <;> cases rng : h.entropy <;> cases created : h.createOK <;>
      cases final : h.reply (lastAttempt h.windows h.reply SecretFileData.tries 0) <;>
      simp_all [writer,replaceWithModes,cleanup]
  have sub : renameCount ((writer parent target json h).ops.take k) ≤ renameCount (writer parent target json h).ops :=
    List.Sublist.countP_le (List.take_sublist ..)
  have noEarly := (first_terminal h.windows h.reply SecretFileData.tries 0).2.2.1
  simp only [installed,List.any_eq_true,List.mem_range,Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨i,hi,ok⟩
    have equal : i = last := by
      by_contra near
      have early : i < last := by omega
      have retry := noEarly i (Nat.zero_le i) early
      simp [ok,transient] at retry
    subst i
    exact ⟨hi,ok⟩
  · rintro ⟨inCut,ok⟩
    exact ⟨last,inCut,ok⟩

theorem installed_full (parent target json : String) (h : Host) :
    let io := writer parent target json h
    installed h io.ops = true ↔ io.finish = .published := by
  have atEnd := visible_rename_iff parent target json h (writer parent target json h).ops.length
  simp only [List.take_length] at atEnd
  dsimp only
  rw [atEnd]
  have counts (t : String) (n : Nat) := count_attempts t target n
  unfold renameCount at counts ⊢
  cases dir : h.mkdirOK <;> cases rng : h.entropy <;> cases created : h.createOK <;>
    cases final : h.reply (lastAttempt h.windows h.reply SecretFileData.tries 0) <;> cases cleanupOK : h.cleanupOK <;>
    simp_all [writer,replaceWithModes,cleanup]

inductive Action
  | post (exchange : Post) (now margin : Int)
  | invalidate (scope : String) (generations : List (String × String))
  | clear (scope : String)

def Action.event : Action → IndexEvent
  | .post x n m => .post x n m
  | .invalidate s gs => .invalidate s gs
  | .clear s => .clear s

inductive Reply
  | file (row : Row) (accepted : Bool)
  | done
  deriving BEq, DecidableEq

structure Plan where
  next : List Row
  reply : Reply
  write : Bool

def plan (digest : String → String) (old : List Row) : Action → Option Plan
  | .post x n m => do
    let c ← candidate digest x
    let w := commit old c n m
    return ⟨w.rows,.file w.result w.accepted,w.accepted⟩
  | .invalidate s gs =>
    let rows := remove old s gs
    some ⟨rows,.done,Pure.uploadRowsChanged rows.length old.length⟩
  | .clear s =>
    let rows := clearScope old s
    some ⟨rows,.done,Pure.uploadRowsChanged rows.length old.length⟩

/-- stopped counts completed operations in writeFileAtomic. At the final
    rename the target may already be visible although the caller never
    receives a result. Returned and unlockError observe the full writer. -/
inductive Exit | returned | unlockError | stopped (completed : Nat)
  deriving BEq, DecidableEq

structure Attempt where
  action : Action
  ready : Bool
  parent : String
  target : String
  /-- Exactly the completed JSON.stringify result for this plan's next
      index, or none on failure before the atomic writer. Codec boundary. -/
  json : Option String
  host : Host
  exit : Exit

structure Result where
  rows : List Row
  published : Bool
  reply : Option Reply
  deriving BEq

def run (digest : String → String) (old : List Row) (a : Attempt) : Result := Id.run do
  let unchanged : Result := ⟨old,false,none⟩
  if !a.ready then return unchanged
  let some p := plan digest old a.action | return unchanged
  if !p.write then return ⟨old,false,if a.exit = .returned then some p.reply else none⟩
  let some bytes := a.json | return unchanged
  let io := writer a.parent a.target bytes a.host
  let ops := match a.exit with | .stopped k => io.ops.take k | _ => io.ops
  let published := installed a.host ops
  let ack := decide (a.exit = .returned ∧ io.finish = .published)
  return ⟨if published then p.next else old,published,if ack then some p.reply else none⟩

theorem returned_write_iff (d : String → String) (old : List Row) (a : Attempt) (p : Plan)
    (bytes : String) (ready : a.ready = true) (planned : plan d old a.action = some p)
    (writes : p.write = true) (rendered : a.json = some bytes) :
    let out := run d old a
    out.reply = some p.reply ↔ a.exit = .returned ∧ out.published = true := by
  cases ex : a.exit <;> simp [run,ready,planned,writes,rendered,ex,installed_full]

/-- A stopped caller has no acknowledgement. The target read by the
    next process changes exactly when the completed prefix includes the
    successful rename, even if the final JS promise was still pending. -/
theorem interrupted_target (d : String → String) (old : List Row) (a : Attempt) (p : Plan)
    (bytes : String) (k : Nat) (ready : a.ready = true) (planned : plan d old a.action = some p)
    (writes : p.write = true) (rendered : a.json = some bytes) :
    let ops := (writer a.parent a.target bytes a.host).ops.take k
    let last := lastAttempt a.host.windows a.host.reply SecretFileData.tries 0
    let reached := decide (last < renameCount ops ∧ a.host.reply last = none)
    run d old {a with exit := .stopped k} = ⟨if reached then p.next else old,reached,none⟩ := by
  have seen := visible_rename_iff a.parent a.target bytes a.host k
  dsimp only at seen ⊢
  cases hit : installed a.host ((writer a.parent a.target bytes a.host).ops.take k) <;>
    simp_all [run]

theorem unlock_error_after_rename (d : String → String) (old : List Row) (a : Attempt) (p : Plan)
    (bytes : String) (ready : a.ready = true) (planned : plan d old a.action = some p)
    (writes : p.write = true) (rendered : a.json = some bytes)
    (done : (writer a.parent a.target bytes a.host).finish = .published) :
    run d old {a with exit := .unlockError} = ⟨p.next,true,none⟩ := by
  have visible := (installed_full a.parent a.target bytes a.host).mpr done
  simp [run,ready,planned,writes,rendered,visible]

private theorem planned_replay (d : String → String) (past : List IndexEvent) (a : Action) (p : Plan)
    (ok : plan d (replay d past) a = some p) : p.next = replay d (a.event :: past) := by
  cases a with
  | post x n m => cases c : candidate d x <;> simp_all [plan,replay,Action.event]; subst p; rfl
  | invalidate s gs => simp_all [plan,replay,Action.event]; subst p; rfl
  | clear s => simp_all [plan,replay,Action.event]; subst p; rfl

theorem visible_step (d : String → String) (past : List IndexEvent) (a : Attempt) :
    let out := run d (replay d past) a
    out.rows = replay d (if out.published then a.action.event :: past else past) := by
  unfold run
  cases rd : a.ready <;> cases p : plan d (replay d past) a.action <;> simp_all
  rename_i next
  cases write : next.write <;> cases json : a.json <;> simp_all
  rw [planned_replay d past a.action next p]
  generalize installed a.host _ = visible
  cases visible <;> rfl

/-- Independently accumulate the reopened target and the projected lock
    history, retaining an event exactly when its rename actually succeeded. -/
def recover (d : String → String) : List Attempt → List Row × List IndexEvent
  | [] => ([],[])
  | a :: rest =>
    let (disk,h) := recover d rest
    let out := run d disk a
    (out.rows,if out.published then a.action.event :: h else h)

theorem recovery_refines (d : String → String) (attempts : List Attempt) :
    (recover d attempts).1 = replay d (recover d attempts).2 := by
  induction attempts with
  | nil => rfl
  | cons a rest ih =>
    simpa [recover,ih] using visible_step d (recover d rest).2 a

private theorem effective_attempt (d : String → String) (attempts : List Attempt) (ev : IndexEvent)
    (mem : ev ∈ (recover d attempts).2) :
    ∃ newer a older, attempts = newer ++ a :: older ∧ a.action.event = ev ∧
      (run d (recover d older).1 a).published = true := by
  induction attempts with
  | nil => simp [recover] at mem
  | cons a rest ih =>
    change ev ∈ (if (run d (recover d rest).1 a).published then a.action.event :: (recover d rest).2
      else (recover d rest).2) at mem
    by_cases ok : (run d (recover d rest).1 a).published = true
    · simp [ok] at mem
      rcases mem with eq | prev
      · exact ⟨[],a,rest,rfl,eq.symm,ok⟩
      · obtain ⟨ns,b,os,rfl,src,pub⟩ := ih prev
        exact ⟨a :: ns,b,os,rfl,src,pub⟩
    · simp [ok] at mem
      obtain ⟨ns,b,os,rfl,src,pub⟩ := ih mem
      exact ⟨a :: ns,b,os,rfl,src,pub⟩

theorem reopened_file_origin (d : String → String) (attempts : List Attempt) (k : Key)
    (now margin : Int) (r : Row) (hit : lookup (recover d attempts).1 k now margin = some r) :
    r.key = k ∧ ∃ post m packet newer a older n delta,
      attempts = newer ++ a :: older ∧ a.action.event = .post post n delta ∧
      (run d (recover d older).1 a).published = true ∧ Published d (recover d attempts).2 post r ∧
      FilesTransport.prepare post.headers (.upload post.upload) = some packet ∧
      post.reply = some m ∧ m.id = some r.file ∧ m.size = some (post.upload.bytes.size : Int) := by
  obtain ⟨mem,key,_⟩ := lookup_bound _ _ _ _ _ hit
  rw [recovery_refines] at mem
  obtain ⟨x,pub⟩ := clean_index_origin _ _ _ mem
  have p := pub
  obtain ⟨_,_,n,delta,history,candidateOk,_⟩ := p
  have eventMem : IndexEvent.post x n delta ∈ (recover d attempts).2 := by simp [history]
  obtain ⟨newer,a,older,atIndex,event,disk⟩ := effective_attempt _ _ _ eventMem
  obtain ⟨packet,m,_,sent,reply,_,id,_,size,_⟩ := candidate_receipt _ _ _ candidateOk
  exact ⟨key,x,m,packet,newer,a,older,n,delta,atIndex,event,disk,pub,sent,reply,id,size⟩

/-- The first request after reopening can reuse a file without a new POST.
    Each attachment may read at a different point in the storage history. -/
structure Reopened where
  attachment : String
  attempts : List Attempt
  now : Int
  margin : Int

def Reopened.worker (d : String → String) (w : Reopened) : RecordedWorker :=
  ⟨w.attachment,(recover d w.attempts).2,[],fun _ => none,false,0,w.now,w.now,w.margin,none⟩

def reopenedMessage (grant : Authorization.Reply Authorization.Issued) (d : String → String)
    (versions : String → Option String) (workers : List Reopened) (attachment : String) : Option String :=
  pickFile (recordedResult grant d versions) (workers.map (Reopened.worker d)) attachment

theorem reopened_message_origin (route : ModelListing.Route) (parse : String → Option Authorization.Url)
    (ref : String) (stores : Authorization.Stores) (d : String → String) (versions : String → Option String)
    (workers : List Reopened) (attachment file : String)
    (wire : reopenedMessage (Inference.stockGrant route parse ref stores).outcome d versions workers attachment = some file) :
    ∃ w ∈ workers, ∃ post row h version packet m newer a older n margin,
      w.attachment = attachment ∧ versions attachment = some version ∧ selectedHeaders route stores ref h ∧
      stockKey d post.headers post.variant = stockKey d h version ∧ row.file = file ∧
      w.attempts = newer ++ a :: older ∧ a.action.event = .post post n margin ∧
      (run d (recover d older).1 a).published = true ∧ Published d (recover d w.attempts).2 post row ∧
      FilesTransport.prepare post.headers (.upload post.upload) = some packet ∧ post.reply = some m ∧
      m.id = some file ∧ m.size = some (post.upload.bytes.size : Int) := by
  have bound : ∀ rw ∈ workers.map (Reopened.worker d), Bound rw.table := by
    intro rw mem
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp mem
    simp [Reopened.worker,Bound]
  obtain ⟨rw,mem,x,row,h,v,m,packet,name,version,auth,pub,key,fileEq,sent,reply,id,size⟩ :=
    wire_accepted_post route parse ref stores d versions _ attachment file bound wire
  obtain ⟨w,belongs,rfl⟩ := List.mem_map.mp mem
  have stored : Published d (recover d w.attempts).2 x row := by
    simpa [Reopened.worker,RecordedWorker.history] using pub
  have witness := stored
  obtain ⟨_,_,n,margin,history,_⟩ := witness
  obtain ⟨newer,a,older,atIndex,event,disk⟩ := effective_attempt d w.attempts
    (.post x n margin) (by simp [history])
  exact ⟨w,belongs,x,row,h,v,packet,m,newer,a,older,n,margin,name,version,auth,key,fileEq,atIndex,event,
    disk,stored,sent,reply,id,size⟩

end HarnessSecurity.UploadStorage
