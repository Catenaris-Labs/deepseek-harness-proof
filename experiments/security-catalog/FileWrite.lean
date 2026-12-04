import Escalation
import «FileWriteProgram.types»

namespace HarnessSecurity.FileWrite
open Pure Escalation

structure Target where
  display : String
  key : String
  deriving DecidableEq, Repr

/-- Reads are indexed by the actual path and policy. A missing answer models a
    failure before the next transfer. The root normalizer includes its fallback. -/
structure Host where
  resolve : String → Option Target
  canonical : String → String
  additional : String → Option String
  temp : String
  under : String → String → Option Bool

def roots (h : Host) (p : Policy) : Option (List String) := do
  if fwNoRoots p.mode then return []
  let extra ← (p.extra.getD []).mapM h.additional
  return ((h.canonical p.workspaceRoot :: extra) ++ [h.canonical "/tmp", h.canonical h.temp]).eraseDups

/-- Stop on the first success or failed inspection, as in the awaited loop. -/
def firstRoot (inspect : String → Option Bool) : List String → Option String
  | [] => none
  | root :: rest => do
    if ← inspect root then return root else firstRoot inspect rest

private theorem extra_origin (f : String → Option String) (xs ys : List String) (r : String)
    (ok : xs.mapM f = some ys) (mem : r ∈ ys) : ∃ x ∈ xs, f x = some r := by
  induction xs generalizing ys with
  | nil => simp at ok; subst ys; simp at mem
  | cons x xs ih =>
    cases first : f x with
    | none => simp [List.mapM_cons,first] at ok
    | some y =>
      cases tail : xs.mapM f with
      | none => simp [List.mapM_cons,first,tail] at ok
      | some rest =>
        simp [List.mapM_cons,first,tail] at ok
        subst ys
        rcases List.mem_cons.mp mem with same | later
        · exact ⟨x,by simp,by simpa [same] using first⟩
        · obtain ⟨arg,hx,value⟩ := ih rest tail later
          exact ⟨arg,List.mem_cons_of_mem _ hx,value⟩

def listedRoot (h : Host) (p : Policy) (r : String) : Prop :=
  r = h.canonical p.workspaceRoot ∨ (∃ x ∈ p.extra.getD [], h.additional x = some r) ∨
  r = h.canonical "/tmp" ∨ r = h.canonical h.temp

theorem root_origin (h : Host) (p : Policy) (rs : List String) (r : String)
    (ok : roots h p = some rs) (mem : r ∈ rs) : listedRoot h p r := by
  by_cases mode : p.mode = "workspace-write"
  · cases extra : (p.extra.getD []).mapM h.additional with
    | none => simp [roots,fwNoRoots,mode,extra] at ok
    | some xs =>
      have eq : ((h.canonical p.workspaceRoot :: xs) ++ [h.canonical "/tmp", h.canonical h.temp]).eraseDups = rs := by
        simpa [roots,fwNoRoots,mode,extra] using ok
      rw [← eq] at mem
      rcases List.mem_append.mp (List.mem_eraseDups.mp mem) with configured | temporary
      · rcases List.mem_cons.mp configured with head | tail
        · exact Or.inl head
        · exact Or.inr (Or.inl (extra_origin _ _ _ _ extra tail))
      · exact Or.inr (Or.inr (by simpa using temporary))
  · simp [roots,fwNoRoots,mode] at ok
    subst rs
    simp at mem

def checked (h : Host) (p : Policy) (initial : Target) : Option Target := do
  if fwUnconfined p.mode then return initial
  if fwReadOnly p.mode then none else
    let fresh ← h.resolve initial.display
    let rs ← roots h p
    let _ ← firstRoot (h.under fresh.key) rs
    return fresh

private theorem root_witness (inspect : String → Option Bool) (rs : List String) (r : String)
    (hit : firstRoot inspect rs = some r) : r ∈ rs ∧ inspect r = some true := by
  induction rs with
  | nil => simp [firstRoot] at hit
  | cons x xs ih =>
    cases hx : inspect x with
    | none => simp [firstRoot,hx] at hit
    | some b =>
      cases b with
      | false =>
        obtain ⟨mem,yes⟩ := ih (by simpa [firstRoot,hx] using hit)
        exact ⟨List.mem_cons_of_mem _ mem,yes⟩
      | true => simp [firstRoot,hx] at hit; subst r; exact ⟨by simp,hx⟩

theorem checked_authority (h : Host) (p : Policy) (initial actual : Target)
    (ok : checked h p initial = some actual) :
    (p.mode = "danger-full-access" ∧ actual = initial) ∨
    (p.mode = "workspace-write" ∧ h.resolve initial.display = some actual ∧
      ∃ rs r, roots h p = some rs ∧ r ∈ rs ∧ h.under actual.key r = some true) := by
  by_cases full : p.mode = "danger-full-access"
  · exact Or.inl ⟨full,by simpa [checked,fwUnconfined,full] using ok.symm⟩
  by_cases readOnly : p.mode = "read-only"
  · simp [checked,fwUnconfined,fwReadOnly,readOnly] at ok
  obtain ⟨fresh,hf,rs,hr,r,hit,eq⟩ := (by
    simpa [checked,fwUnconfined,fwReadOnly,full,readOnly,Option.bind_eq_some_iff] using ok :
    ∃ fresh, h.resolve initial.display = some fresh ∧ ∃ rs, roots h p = some rs ∧
      ∃ r, firstRoot (h.under fresh.key) rs = some r ∧ fresh = actual)
  subst actual
  have mode : p.mode = "workspace-write" := by
    by_contra other
    simp [roots,fwNoRoots,other] at hr
    subst rs
    simp [firstRoot] at hit
  exact Or.inr ⟨mode,hf,rs,r,hr,root_witness _ _ _ hit⟩

inductive Intent | unconditional | create | replace (version : String) deriving Repr, DecidableEq
inductive State | missing | file (version : String) | other deriving Repr, DecidableEq

def compatible : Intent → State → Bool
  | _, .other | .create, .file _ | .replace _, .missing => false
  | .replace v, .file w => v == w
  | _, _ => true

inductive Operation | link | replace | rename deriving Repr, DecidableEq
structure Attempt where
  operation : Operation
  path : String
  content : String
  deriving Repr, DecidableEq

/-- The supplied boolean denotes ENOENT at the Windows replacement call.
    Staging or cancellation failures before publication yield an empty trace. -/
def operations (i : Intent) (platform : String) (hasMode missingOnReplace : Bool) : List Operation :=
  if i = .create then [.link]
  else if fwReplace platform hasMode then
    if missingOnReplace then [.replace,.rename] else [.replace]
  else [.rename]

structure IOView where
  probe : String → Option State
  staged : String → Bool
  hasMode : Bool
  platform : String
  missingOnReplace : Bool

def publish (h : Host) (policy : Option Policy) (initial : Target) (i : Intent)
    (v : IOView) (content : String) : List Attempt := Id.run do
  let some p := policy | return []
  let some actual := checked h p initial | return []
  let some state := v.probe actual.key | return []
  if !(compatible i state && v.staged actual.key) then return []
  return (operations i v.platform ((state matches .file _) && v.hasMode) v.missingOnReplace).map
    fun op => ⟨op,actual.key,content⟩

theorem publication_bound (h : Host) (policy : Option Policy) (initial : Target) (i : Intent)
    (v : IOView) (content : String) (attempt : Attempt)
    (occurs : attempt ∈ publish h policy initial i v content) :
    ∃ p actual state, policy = some p ∧ checked h p initial = some actual ∧
      v.probe actual.key = some state ∧ compatible i state = true ∧ v.staged actual.key = true ∧
      attempt.path = actual.key ∧ attempt.content = content ∧
      ((p.mode = "danger-full-access" ∧ actual = initial) ∨
       (p.mode = "workspace-write" ∧ h.resolve initial.display = some actual ∧
         ∃ rs r, roots h p = some rs ∧ r ∈ rs ∧ h.under attempt.path r = some true)) := by
  cases hp : policy with
  | none => simp [publish,hp] at occurs
  | some p =>
    cases ht : checked h p initial with
    | none => simp [publish,hp,ht] at occurs
    | some actual =>
      cases hs : v.probe actual.key with
      | none => simp [publish,hp,ht,hs] at occurs
      | some state =>
        by_cases gate : (compatible i state && v.staged actual.key) = true
        · obtain ⟨op,_,rfl⟩ := (by
            simpa [publish,hp,ht,hs,gate] using occurs :
            ∃ op ∈ operations i v.platform ((state matches .file _) && v.hasMode) v.missingOnReplace,
              (⟨op,actual.key,content⟩ : Attempt) = attempt)
          exact ⟨p,actual,state,rfl,ht,hs,(Bool.and_eq_true_iff.mp gate).1,
            (Bool.and_eq_true_iff.mp gate).2,rfl,rfl,checked_authority _ _ _ _ ht⟩
        · simp [publish,hp,ht,hs,gate] at occurs

/-- If this publication needs a mode different from the current session's,
    its authorization names this write call, and preserves its roots and session. -/
theorem widened_write_approved (h : Host) (base : Policy) (agent : Option Nat) (callId : String)
    (args : Args) (d : Decision) (log : List Event) (initial : Target) (i : Intent)
    (v : IOView) (content : String) (attempt : Attempt) :
    let c : Call := ⟨agent,"write",callId⟩
    let s := savedFor c log
    let result := fromHistory .file base c args d log
    attempt ∈ publish h result.output initial i v content →
      ∃ p, result.output = some p ∧ (p.mode = s.mode.getD base.mode ∨
        ∃ why, args.desired = some p.mode ∧ args.justification = some why ∧
          escalationWider (s.mode.getD base.mode) p.mode = true ∧
          admitted c {d with policy := s.policy.getD d.policy} ∧
          result.asked = some (question c p.mode why) ∧ p.workspaceRoot = base.workspaceRoot ∧
          p.extra = base.extra ∧ p.sessionId = base.sessionId) := by
  intro c s result occurs
  obtain ⟨p,_,_,hp,_⟩ := publication_bound _ _ _ _ _ _ _ occurs
  refine ⟨p,hp,?_⟩
  by_cases same : p.mode = s.mode.getD base.mode
  · exact Or.inl same
  obtain ⟨why,m,j,_,wide,granted,asked,root,extra,sid⟩ :=
    changed_requires_approval .file {base with mode := s.mode.getD base.mode} c args
      {d with policy := s.policy.getD d.policy} p hp same
  exact Or.inr ⟨why,m,j,wide,granted,asked,root,extra,sid⟩


/-- In JavaScript, case folding and dirname follow the host platform. stat
    distinguishes a missing entry from an inspection error. Root and ancestor
    observations may differ, even when both refer to the same spelling. -/
structure PathView where
  spelling : String → String
  separator : String
  parent : String → String
  rootStat : String → Option (Option (Nat × Nat))
  ancestorStat : String → String → Option (Option (Nat × Nat))

def lexical (v : PathView) (path root : String) : Bool :=
  let a := v.spelling path
  let b := v.spelling root
  a == b || a.startsWith (if b.endsWith v.separator then b else b ++ v.separator)

def walk (v : PathView) (root : String) (id : Nat × Nat) : Nat → String → Option Bool
  | 0, _ => none
  | n+1, path => do
    let stat ← v.ancestorStat root path
    if stat = some id then return true
    let parent := v.parent path
    if parent = path then return false
    walk v root id n parent

def containsPath (v : PathView) (budget : Nat) (path root : String) : Option Bool := do
  if lexical v path root then return true
  let info ← v.rootStat root
  match info with
  | none => return false
  | some id => walk v root id budget path

/-- A concrete witness consists of zero or more dirname steps followed by a
    matching device and inode. Every earlier stat returned normally. -/
inductive AncestorHit (v : PathView) (root : String) (id : Nat × Nat) : String → Prop
  | here {path} (found : v.ancestorStat root path = some (some id)) : AncestorHit v root id path
  | parent {path seen} (earlier : v.ancestorStat root path = some seen) (different : seen ≠ some id)
      (moves : v.parent path ≠ path) (later : AncestorHit v root id (v.parent path)) :
      AncestorHit v root id path

private theorem walk_hit (v : PathView) (root : String) (id : Nat × Nat) (n : Nat) (path : String)
    (ok : walk v root id n path = some true) : AncestorHit v root id path := by
  induction n generalizing path with
  | zero => simp [walk] at ok
  | succ n ih =>
    cases hs : v.ancestorStat root path with
    | none => simp [walk,hs] at ok
    | some seen =>
      by_cases same : seen = some id
      · exact .here (by simpa [same] using hs)
      by_cases stop : v.parent path = path
      · simp [walk,hs,same,stop] at ok
      exact .parent hs same stop (ih _ (by simpa [walk,hs,same,stop] using ok))

private theorem hit_walk (v : PathView) (r : String) (id : Nat × Nat) (p : String)
    (hit : AncestorHit v r id p) : ∃ n, walk v r id n p = some true := by
  induction hit with
  | here found => exact ⟨1,by simp [walk,found]⟩
  | parent seen diff moves _ ih =>
    obtain ⟨n,ok⟩ := ih
    exact ⟨n+1,by simp [walk,seen,moves,ok]⟩

theorem path_allowed_iff (v : PathView) (path root : String) :
    (∃ n, containsPath v n path root = some true) ↔ lexical v path root = true ∨
      ∃ id, v.rootStat root = some (some id) ∧ AncestorHit v root id path := by
  by_cases lex : lexical v path root = true
  · simp [containsPath,lex]
  cases hs : v.rootStat root with
  | none => simp [containsPath,lex,hs]
  | some info =>
    cases info with
    | none => simp [containsPath,lex,hs]
    | some id =>
      simp only [containsPath,lex,hs,Bool.false_eq_true,↓reduceIte,
        Option.some.injEq,exists_eq_left',false_or]
      exact ⟨fun ⟨n,ok⟩ => walk_hit _ _ _ n _ ok, hit_walk _ _ _ _⟩

/-- For any finite observation containing a publication, the destination handed
    to link/rename/replace is the fresh key covered by a particular policy root. -/
theorem workspace_publication (h : Host) (v : PathView) (budget : Nat) (p : Policy)
    (initial : Target) (i : Intent) (io : IOView) (text : String) (a : Attempt)
    (workspace : p.mode = "workspace-write")
    (occurs : a ∈ publish {h with under := containsPath v budget} (some p) initial i io text) :
    ∃ fresh rs r, h.resolve initial.display = some fresh ∧ a.path = fresh.key ∧ a.content = text ∧
      roots h p = some rs ∧ r ∈ rs ∧ listedRoot h p r ∧
      (lexical v a.path r = true ∨ ∃ id, v.rootStat r = some (some id) ∧ AncestorHit v r id a.path) := by
  obtain ⟨_,actual,_,eq,_,_,_,_,path,content,authority⟩ := publication_bound _ _ _ _ _ _ _ occurs
  cases eq
  rcases authority with ⟨full,_⟩ | ⟨_,fresh,rs,r,rootsOk,member,allow⟩
  · simp [workspace] at full
  · exact ⟨actual,rs,r,fresh,path,content,rootsOk,member,root_origin _ _ _ _ rootsOk member,(path_allowed_iff ..).1 ⟨budget,allow⟩⟩

end HarnessSecurity.FileWrite
