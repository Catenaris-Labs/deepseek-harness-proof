import «SpillCleanupProgram.types»

namespace HarnessSecurity.SpillCleanup
open Pure

structure Host where
  platform : String
  uid : Option Nat
  /-- The host's JS lowercase canonical path, used only on Windows. -/
  lower : String → String

inductive Kind | dir | file | link | other deriving DecidableEq
structure Stat where
  kind : Kind
  uid : Nat
  mode : Nat
  /-- Node's observed stringified device and inode. -/
  dev : String
  ino : String
  /-- Exact ticks at a common positive scale per millisecond. -/
  time : Int
  deriving BEq

def fallback (h : Host) := scFallback h.platform h.uid.isSome
def trusted (h : Host) (s : Stat) := s.kind == .dir &&
  (fallback h || scOwnerMode s.uid (h.uid.getD 0) (s.mode &&& scWriteMask.toNat))

structure Edge where
  parent : Stat
  childUid : Nat

def edgeOK (h : Host) (e : Edge) := e.parent.kind == .dir &&
  scParentOK ((e.parent.mode &&& scWriteMask.toNat) != 0) ((e.parent.mode &&& scStickyMask.toNat) != 0)
    e.childUid (h.uid.getD 0)

structure Inspection where
  initial : Option Stat
  canonical : Option (String × Stat)
  /-- none includes failed ancestor or child lstat. Edges run to the filesystem root. -/
  ancestry : Option (List Edge)

structure Root where
  path : String
  identity : String
  prune : Bool
  deriving BEq

def resolve (h : Host) (allowAlias prune : Bool) (x : Inspection) : Option Root :=
  match x.initial, x.canonical with
  | some first, some (p,s) =>
    let initialOK := if first.kind == .link then allowAlias else trusted h first
    if initialOK && trusted h s && (fallback h || x.ancestry.any (fun es => es.all (edgeOK h))) then
      let key := if h.platform == "win32" then h.lower p else s.dev ++ ":" ++ s.ino
      some ⟨p,key,prune⟩
    else none
  | _,_ => none

def matchesName (pre : String) (size : Nat) (charOK : Int → Bool) (name : String) :=
  name.startsWith pre && (name.toList.drop pre.length).length == size &&
  (name.toList.drop pre.length).all (fun c => charOK c.toNat)
def defaultName := matchesName scRootPrefix scRootSize.toNat scRootChar
def sessionName := matchesName scSessionPrefix scSessionSize.toNat scSessionChar

def join (p n : String) := if p.endsWith "/" then p ++ n else p ++ "/" ++ n

/-- JS Map keeps the first insertion position, the last accepted canonical
    path, and the conjunction of every prune permission for that identity. -/
def collapse (rows : List Root) := (rows.map Root.identity).eraseDups.filterMap fun key => do
  let same := rows.filter (fun r => r.identity == key)
  let last ← same.getLast?
  return {last with prune := same.foldl (fun v (r : Root) => scMergePrune v r.prune) true}

def gather (h : Host) (base : String) (names : List String) (discover : String → Inspection)
    (active : Inspection) :=
  collapse ((names.filter defaultName).filterMap (fun n => resolve h false true (discover (join base n))) ++
    (resolve h true false active).toList)

def recheck (h : Host) (inspect : String → Inspection) (roots : List Root) :=
  collapse (roots.filterMap (fun r => resolve h false r.prune (inspect r.path)))

inductive Read (α : Type) | gone | failed | ok (value : α)
structure Entry where
  name : String
  stat : Read Stat
structure Directory where
  name : String
  stat : Read Stat
  entries : Option (List Entry)
  removeOK : Bool

inductive Op | unlink (path : String) | pruneSession (path : String) | pruneRoot (path : String)
  deriving DecidableEq
structure Scan where
  ops : List Op
  mayPrune : Bool
  deriving BEq

def expired (cutoff : Int) (s : Stat) := s.kind == .file && !scKeepTime s.time cutoff
def fileOps (dir : String) (cutoff : Int) (e : Entry) : List Op :=
  match e.stat with
  | .ok s => if expired cutoff s then [.unlink (join dir e.name)] else []
  | _ => []

/-- The source decrements remaining after attempting unlink, including when
    the attempt fails. Only the host's rmdir enforces actual emptiness. -/
def countedGone (cutoff : Int) (e : Entry) := match e.stat with
  | .gone => true | .failed => false | .ok s => expired cutoff s

def scanDir (h : Host) (root : Root) (cutoff : Int) (d : Directory) : Scan :=
  if !sessionName d.name then ⟨[],false⟩ else match d.stat with
  | .gone | .failed => ⟨[],true⟩
  | .ok s =>
    if !trusted h s then ⟨[],false⟩ else match d.entries with
    | none => ⟨[],false⟩
    | some entries =>
      let dir := join root.path d.name
      let prune := entries.all (countedGone cutoff)
      ⟨entries.flatMap (fileOps dir cutoff) ++ (if prune then [.pruneSession dir] else []), prune && d.removeOK⟩

def scanRoot (h : Host) (root : Root) (cutoff : Int) (children : Option (List Directory)) : List Op :=
  match children with
  | none => []
  | some dirs =>
    let scans := dirs.map (scanDir h root cutoff)
    scans.flatMap Scan.ops ++ (if root.prune && scans.all Scan.mayPrune then [.pruneRoot root.path] else [])

def startup (h : Host) (base : String) (names : List String) (discover : String → Inspection)
    (active : Inspection) (inspect : String → Inspection) (children : String → Option (List Directory))
    (now days scale : Int) :=
  if scEnabled days then
    let cutoff := scCutoff now days * scale
    (recheck h inspect (gather h base names discover active)).flatMap fun r => scanRoot h r cutoff (children r.path)
  else []

theorem disabled_no_sweep (h : Host) (base : String) (names : List String) (d : String → Inspection)
    (a : Inspection) (inspect : String → Inspection) (children : String → Option (List Directory)) (now scale : Int) :
    startup h base names d a inspect children now 0 scale = [] := rfl

theorem trusted_posix_iff (h : Host) (s : Stat) (uid : Nat) (posix : h.platform ≠ "win32") (known : h.uid = some uid) :
    trusted h s = true ↔ s.kind = .dir ∧ s.uid = uid ∧ (s.mode &&& 18) = 0 := by
  simp [trusted,fallback,scFallback,scOwnerMode,scWriteMask,known,posix]

theorem ancestry_required (h : Host) (allowAlias prune : Bool) (x : Inspection) (r : Root)
    (posix : fallback h = false) (ok : resolve h allowAlias prune x = some r) :
    ∃ es, x.ancestry = some es ∧ ∀ e ∈ es, edgeOK h e = true := by
  cases hf : x.initial <;> cases hc : x.canonical <;> simp only [resolve,hf,hc, reduceCtorEq] at ok
  simp [posix] at ok
  cases ha : x.ancestry <;> simp_all [Option.any]

theorem canonical_trusted (h : Host) (allowAlias prune : Bool) (x : Inspection) (r : Root)
    (ok : resolve h allowAlias prune x = some r) :
    ∃ s, x.canonical = some (r.path,s) ∧ trusted h s = true ∧ r.prune = prune := by
  cases hf : x.initial <;> cases hc : x.canonical <;> simp only [resolve,hf,hc, reduceCtorEq] at ok
  simp at ok
  obtain ⟨⟨⟨_,trust⟩,_⟩,rfl⟩ := ok
  exact ⟨_,rfl,trust,rfl⟩

theorem live_identity_protected (rows : List Root) (key : String)
    (keep : ∃ r ∈ rows, r.identity = key ∧ r.prune = false) :
    ∀ r ∈ collapse rows, r.identity = key → r.prune = false := by
  intro r hr
  simp only [collapse,List.mem_filterMap] at hr
  obtain ⟨k,_,row⟩ := hr
  generalize ha : rows.filter (fun r => r.identity == k) = same at row
  cases hl : same.getLast? with
  | none => simp [hl] at row
  | some last =>
    simp [hl] at row
    subst r
    have lastIn : last ∈ same := List.mem_of_getLast? hl
    rw [← ha,List.mem_filter] at lastIn
    have sameKey : last.identity = k := by simpa using lastIn.2
    intro hit
    have kk : k = key := sameKey.symm.trans hit
    obtain ⟨keepRow,mem,id,off⟩ := keep
    have kept : keepRow ∈ same := by simp [← ha,mem,id,kk]
    have aux (xs : List Root) (b : Bool) :
        xs.foldl (fun v (r : Root) => scMergePrune v r.prune) b = (b && xs.all Root.prune) := by
      induction xs generalizing b with
      | nil => simp
      | cons x xs ih => rw [List.foldl_cons, ih]; simp [scMergePrune,Bool.and_assoc]
    simp [aux]
    exact ⟨keepRow,kept,off⟩

theorem gathered_active_protected (h : Host) (base : String) (names : List String)
    (discover : String → Inspection) (a : Inspection) (live : Root)
    (admitted : resolve h true false a = some live) (r : Root)
    (listed : r ∈ gather h base names discover a) (id : r.identity = live.identity) : r.prune = false := by
  apply live_identity_protected _ _ _ r listed id
  obtain ⟨_,_,_,prune⟩ := canonical_trusted _ _ _ _ _ admitted
  exact ⟨live, by simp [admitted], rfl, prune⟩

theorem rechecked_active_protected (h : Host) (inspect : String → Inspection) (roots : List Root)
    (live resolved : Root) (listed : live ∈ roots) (protectedRoot : live.prune = false)
    (admitted : resolve h false live.prune (inspect live.path) = some resolved)
    (r : Root) (swept : r ∈ recheck h inspect roots) (id : r.identity = resolved.identity) :
    r.prune = false := by
  apply live_identity_protected _ _ _ r swept id
  obtain ⟨_,_,_,prune⟩ := canonical_trusted _ _ _ _ _ admitted
  exact ⟨resolved, List.mem_filterMap.mpr ⟨live,listed,admitted⟩, rfl, prune.trans protectedRoot⟩

private theorem collapse_origin (rows : List Root) (r : Root) (member : r ∈ collapse rows) :
    ∃ prior ∈ rows, prior.path = r.path ∧ prior.identity = r.identity := by
  simp only [collapse,List.mem_filterMap] at member
  obtain ⟨k,_,record⟩ := member
  generalize he : rows.filter (fun v => v.identity == k) = group at record
  cases hl : group.getLast? with
  | none => simp [hl] at record
  | some last =>
    simp [hl] at record
    subst r
    have mem := List.mem_of_getLast? hl
    rw [← he,List.mem_filter] at mem
    exact ⟨last,mem.1,rfl,rfl⟩

theorem rechecked_posix_directory (h : Host) (inspect : String → Inspection) (roots : List Root)
    (r : Root) (member : r ∈ recheck h inspect roots) (posix : fallback h = false) :
    ∃ candidate ∈ roots, ∃ s es, (inspect candidate.path).canonical = some (r.path,s) ∧
      trusted h s = true ∧ (inspect candidate.path).ancestry = some es ∧ ∀ e ∈ es, edgeOK h e = true := by
  obtain ⟨prior,mem,path,_⟩ := collapse_origin _ _ member
  obtain ⟨candidate,selected,admit⟩ := List.mem_filterMap.mp mem
  obtain ⟨s,hs,trust,_⟩ := canonical_trusted _ _ _ _ _ admit
  obtain ⟨es,hpath,edges⟩ := ancestry_required _ _ _ _ _ posix admit
  exact ⟨candidate,selected,s,es,path ▸ hs,trust,hpath,edges⟩

theorem unlink_file_iff (dir p : String) (cutoff : Int) (e : Entry) :
    .unlink p ∈ fileOps dir cutoff e ↔ ∃ s, e.stat = .ok s ∧ s.kind = .file ∧
      s.time < cutoff ∧ p = join dir e.name := by
  cases he : e.stat <;> simp [fileOps,he,expired,scKeepTime]
  simp [and_assoc]

theorem unlink_in_dir_iff (h : Host) (r : Root) (d : Directory) (p : String) (cutoff : Int) :
    .unlink p ∈ (scanDir h r cutoff d).ops ↔
    sessionName d.name = true ∧ ∃ s entries, d.stat = .ok s ∧ trusted h s = true ∧ d.entries = some entries ∧
    ∃ e ∈ entries, ∃ f, e.stat = .ok f ∧ f.kind = .file ∧ f.time < cutoff ∧ p = join (join r.path d.name) e.name := by
  cases name : sessionName d.name <;> cases st : d.stat <;> simp [scanDir,name,st]
  rename_i s
  cases trust : trusted h s with
  | false => simp
  | true =>
    cases ls : d.entries <;> simp
    simp [unlink_file_iff]

theorem unlink_in_root_iff (h : Host) (r : Root) (dirs : Option (List Directory)) (p : String) (cutoff : Int) :
    .unlink p ∈ scanRoot h r cutoff dirs ↔ ∃ ds, dirs = some ds ∧ ∃ d ∈ ds, .unlink p ∈ (scanDir h r cutoff d).ops := by
  cases dirs with
  | none => simp [scanRoot]
  | some ds => simp [scanRoot]

private theorem file_ops_no_root (dir p : String) (cutoff : Int) (e : Entry) :
    Op.pruneRoot p ∉ fileOps dir cutoff e := by
  cases hs : e.stat <;> simp [fileOps,hs]

private theorem dir_ops_no_root (h : Host) (r : Root) (d : Directory) (p : String) (cutoff : Int) :
    Op.pruneRoot p ∉ (scanDir h r cutoff d).ops := by
  cases hn : sessionName d.name <;> cases hs : d.stat <;> simp [scanDir,hn,hs]
  rename_i s
  cases ht : trusted h s with
  | false => simp
  | true =>
    cases he : d.entries <;> simp
    exact fun e _ => file_ops_no_root _ _ _ e

theorem root_prune_iff (h : Host) (r : Root) (p : String) (cutoff : Int) (children : Option (List Directory)) :
    .pruneRoot p ∈ scanRoot h r cutoff children ↔
    ∃ ds, children = some ds ∧ r.prune = true ∧
      (∀ d ∈ ds, (scanDir h r cutoff d).mayPrune = true) ∧ p = r.path := by
  cases children <;> simp [scanRoot,dir_ops_no_root,and_assoc]

theorem startup_unlink_authorized (h : Host) (base : String) (names : List String) (d : String → Inspection)
    (a : Inspection) (inspect : String → Inspection) (children : String → Option (List Directory))
    (now scale : Int) (p : String) (called : .unlink p ∈ startup h base names d a inspect children now scDays scale) :
    ∃ r ∈ recheck h inspect (gather h base names d a), ∃ dirs dir s entries e f,
      children r.path = some dirs ∧ dir ∈ dirs ∧ sessionName dir.name = true ∧ dir.stat = .ok s ∧ trusted h s = true ∧
      dir.entries = some entries ∧ e ∈ entries ∧ e.stat = .ok f ∧ f.kind = .file ∧
      f.time < scCutoff now scDays * scale ∧ p = join (join r.path dir.name) e.name := by
  simp [startup,scEnabled,scDays] at called
  obtain ⟨r,mem,hp⟩ := called
  obtain ⟨ds,hds,dir,hd,hin⟩ := (unlink_in_root_iff ..).mp hp
  obtain ⟨name,s,es,st,trust,ls,e,he,f,hf,kind,time,path⟩ := (unlink_in_dir_iff ..).mp hin
  exact ⟨r,mem,ds,dir,s,es,e,f,hds,hd,name,st,trust,ls,he,hf,kind,time,path⟩

theorem unrelated_temp_entries_ignored (h : Host) (base : String) (left right : List String)
    (d : String → Inspection) (a : Inspection) (inspect : String → Inspection)
    (children : String → Option (List Directory)) (now days scale : Int)
    (sameCandidates : left.filter defaultName = right.filter defaultName) :
    startup h base left d a inspect children now days scale =
      startup h base right d a inspect children now days scale := by
  simp only [startup,gather,sameCandidates]

/-- Changing the contents of any number of unselected directories leaves
    every removal request, including its position in the trace, unchanged. -/
theorem startup_ignores_outside_roots (h : Host) (base : String) (names : List String)
    (d : String → Inspection) (a : Inspection) (inspect : String → Inspection)
    (left right : String → Option (List Directory)) (now days scale : Int)
    (same : ∀ r ∈ recheck h inspect (gather h base names d a), left r.path = right r.path) :
    startup h base names d a inspect left now days scale =
      startup h base names d a inspect right now days scale := by
  unfold startup
  split
  · generalize ha : recheck h inspect (gather h base names d a) = roots at same ⊢
    clear ha
    induction roots with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.flatMap_cons]
      rw [same r (by simp), ih (fun v hv => same v (List.mem_cons_of_mem _ hv))]
  · rfl

end HarnessSecurity.SpillCleanup
