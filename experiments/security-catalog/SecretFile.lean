import SecretFileData
import «SecretFileProgram.types»

namespace HarnessSecurity.SecretFile
open SecretFileData

/-- none denotes successful rename. Failures carry the Node error code. -/
abbrev Replies := Nat → Option String

def transient (windows : Bool) : Option String → Bool
  | none => false
  | some code => Pure.sfTransient windows code

def lastAttempt (windows : Bool) (reply : Replies) : Nat → Nat → Nat
  | 0,i => i
  | n+1,i => if transient windows (reply i) then lastAttempt windows reply n (i+1) else i

theorem first_terminal (win : Bool) (f : Replies) (n i : Nat) :
    let last := lastAttempt win f n i
    i ≤ last ∧ last ≤ i+n ∧ (∀ j, i ≤ j → j < last → transient win (f j) = true) ∧
      (last = i+n ∨ transient win (f last) = false) := by
  induction n generalizing i with
  | zero => simp [lastAttempt]; omega
  | succ n ih =>
    cases t : transient win (f i) with
    | false => simp [lastAttempt,t]; omega
    | true =>
      simp only [lastAttempt,t,ite_true]
      obtain ⟨lo,hi,before,stop⟩ := ih (i+1)
      refine ⟨by omega,by omega,?_,?_⟩
      · intro j start lt
        by_cases eq : i = j
        · simpa [← eq] using t
        · exact before j (by omega) lt
      · rcases stop with bound | done
        · left; omega
        · exact Or.inr done

def delay : Nat → Nat
  | 0 => initialDelay
  | n+1 => (Pure.sfNextDelay (delay n)).toNat

abbrev Entropy := { bytes : List UInt8 // bytes.length = 6 }

def alphabet := "0123456789abcdef".toList

def digit (n : Nat) := alphabet[n % 16]?.getD '0'

private theorem digit_mem (n : Nat) : digit n ∈ alphabet := by
  have idx : n % 16 < alphabet.length := by change n % 16 < 16; omega
  simp [digit,List.getElem?_eq_getElem idx]

def hexChars : List UInt8 → List Char
  | [] => []
  | b::bs => digit (b.toNat / 16) :: digit b.toNat :: hexChars bs

def hexSuffix (sample : Entropy) := String.ofList (hexChars sample.val)

theorem suffix_shape (sample : Entropy) :
    (hexSuffix sample).length = 12 ∧ ∀ c ∈ (hexSuffix sample).toList, c ∈ alphabet := by
  have shape (bs : List UInt8) : (hexChars bs).length = 2*bs.length ∧ ∀ c ∈ hexChars bs, c ∈ alphabet := by
    induction bs with
    | nil => simp [hexChars]
    | cons b bs ih =>
      constructor
      · simp [hexChars,ih.1]; omega
      · intro c hc
        simp only [hexChars,List.mem_cons] at hc
        rcases hc with rfl | rfl | h
        · exact digit_mem _
        · exact digit_mem _
        · exact ih.2 _ h
  simpa [hexSuffix,sample.property] using shape sample.val

structure Host where
  mkdirOK : Bool
  -- Successful entropy samples are six bytes rendered as twelve hex digits.
  entropy : Option Entropy
  createOK : Bool
  windows : Bool
  reply : Replies
  cleanupOK : Bool

inductive Op where
  | mkdir (path : String) (mode : Nat)
  | create (temp content : String) (mode : Nat) (flag : String)
  | rename (temp target : String)
  | wait (ms : Nat)
  | remove (temp : String)
  deriving BEq, DecidableEq, Repr

inductive Finish where
  | mkdirFailed | entropyFailed | createFailed | renameFailed | cleanupFailed | published
  deriving BEq, DecidableEq, Repr

structure Run where
  ops : List Op
  finish : Finish
  deriving BEq, DecidableEq, Repr

def tempName (target : String) (sample : Entropy) := target ++ joiner ++ hexSuffix sample ++ ending

def cleanup (ops : List Op) (temp : String) (cause : Finish) (ok : Bool) : Run :=
  ⟨ops ++ [.remove temp],if ok then cause else .cleanupFailed⟩

def renames (temp target : String) (last : Nat) : List Op :=
  (List.range last).flatMap (fun i => [.rename temp target,.wait (delay i)]) ++ [.rename temp target]

def replaceWithModes (fileMode dirMode : Nat) (parent target content : String) (h : Host) : Run := Id.run do
  let dirs := [Op.mkdir parent dirMode]
  if !h.mkdirOK then return ⟨dirs,.mkdirFailed⟩
  let some entropy := h.entropy | return ⟨dirs,.entropyFailed⟩
  let temp := tempName target entropy
  let start := dirs ++ [.create temp content fileMode flag]
  if !h.createOK then return cleanup start temp .createFailed h.cleanupOK
  let last := lastAttempt h.windows h.reply tries 0
  let ops := start ++ renames temp target last
  if (h.reply last).isNone then return ⟨ops,.published⟩
  return cleanup ops temp .renameFailed h.cleanupOK

def replace (site : Site) := replaceWithModes (modes site).1 (modes site).2

theorem publish_iff (site : Site) (parent target content : String) (h : Host) :
    (replace site parent target content h).finish = .published ↔
    h.mkdirOK = true ∧ h.entropy.isSome = true ∧ h.createOK = true ∧
      h.reply (lastAttempt h.windows h.reply tries 0) = none := by
  cases a : h.mkdirOK <;> cases b : h.entropy <;> cases c : h.createOK <;>
    cases d : h.reply (lastAttempt h.windows h.reply tries 0) <;> cases e : h.cleanupOK <;>
    simp [replace,replaceWithModes,cleanup,a,b,c,d,e]

theorem publish_trace (site : Site) (parent target content : String) (h : Host)
    (published : (replace site parent target content h).finish = .published) :
    ∃ entropy last, h.entropy = some entropy ∧ last ≤ 8 ∧ h.reply last = none ∧
      (∀ j < last, transient h.windows (h.reply j) = true) ∧
      (replace site parent target content h).ops =
        [.mkdir parent 448,.create (tempName target entropy) content 384 "wx"] ++
          renames (tempName target entropy) target last := by
  obtain ⟨dir,has,wrote,done⟩ := (publish_iff ..).mp published
  cases ent : h.entropy with
  | none => simp [ent] at has
  | some sample =>
    let i := lastAttempt h.windows h.reply tries 0
    obtain ⟨_,bound,prior,_⟩ := first_terminal h.windows h.reply tries 0
    refine ⟨sample,i,rfl,by simpa [i,tries] using bound,done,fun j lt => prior j (Nat.zero_le j) lt,?_⟩
    cases site <;> simp [replace,replaceWithModes,dir,ent,wrote,done,modes,flag,i]

private theorem renames_no_create (temp target file value : String) (m : Nat) (f : String) (n : Nat) :
    Op.create file value m f ∉ renames temp target n := by simp [renames]

/-- Even an unsuccessful or partially completed write requested owner-only
permissions at creation, and wrote to the sibling name with exclusive create. -/
theorem secret_create_iff (site : Site) (parent target content : String) (h : Host)
    (file value : String) (m : Nat) (f : String) :
    .create file value m f ∈ (replace site parent target content h).ops ↔
    h.mkdirOK = true ∧ ∃ entropy, h.entropy = some entropy ∧ file = tempName target entropy ∧
      value = content ∧ m = 384 ∧ f = "wx" := by
  cases a : h.mkdirOK <;> cases b : h.entropy <;> cases c : h.createOK <;>
    cases d : h.reply (lastAttempt h.windows h.reply tries 0) <;> cases site <;>
    simp [replace,replaceWithModes,cleanup,a,b,c,d,renames_no_create,modes,flag]

/-- POSIX permission bits retained by the process umask at fresh creation.
Windows ACLs and permissions of already-existing directories are external. -/
theorem posix_owner_only (site : Site) (kept : BitVec 9) :
    (BitVec.ofNat 9 (modes site).1 &&& kept &&& 63) = 0 ∧
    (BitVec.ofNat 9 (modes site).2 &&& kept &&& 63) = 0 := by
  cases site <;> simp only [modes] <;> bv_decide

inductive Edit where
  | ref (unset present : Bool)
  | record (returned admitted : Bool)
  | erase (present : Bool)
  | migration (recognized : Bool)
  deriving Repr

def Edit.site : Edit → Site
  | .ref .. => .ref | .record .. => .record | .erase .. => .erase | .migration .. => .migration

def Edit.changes : Edit → Bool
  | .ref unset present => !Pure.sfSkipRef unset present
  | .record returned admitted => !Pure.sfSkipRecord returned && admitted
  | .erase present => !Pure.sfSkipDelete present
  | .migration recognized => !Pure.sfSkipMigration recognized

structure Context where
  -- Reached the locked callback and completed its pre-render disk read.
  ready : Bool
  -- YAML text returned by the renderer, absent if preparation failed.
  rendered : Option String
  -- Completion of the local post-commit callback and lock removal.
  afterOK : Bool
  unlockOK : Bool

structure Evidence where
  file : Option Run := none
  notice : Option Site := none
  acknowledgedWrite : Bool := false
  deriving BEq

/-- Counts this mutation's post-commit notification (migration's log call).
Reconciliation can emit its own earlier notifications. A successful no-op is
not an acknowledgment of a write. -/
def mutation (edit : Edit) (parent target : String) (ctx : Context) (h : Host) : Evidence := Id.run do
  if !ctx.ready || !edit.changes then return {}
  let some text := ctx.rendered | return {}
  let r := replace edit.site parent target text h
  if r.finish ≠ .published then return {file := some r}
  return ⟨some r,some edit.site,ctx.afterOK && ctx.unlockOK⟩

theorem notice_iff (edit : Edit) (parent target : String) (ctx : Context) (h : Host) (s : Site) :
    (mutation edit parent target ctx h).notice = some s ↔ ctx.ready = true ∧ edit.changes = true ∧
    ∃ text, ctx.rendered = some text ∧ (replace edit.site parent target text h).finish = .published ∧ s = edit.site := by
  cases a : ctx.ready <;> cases b : edit.changes <;> cases c : ctx.rendered with
  | none => simp [mutation,a,b,c]
  | some text =>
    cases d : (replace edit.site parent target text h).finish <;> simp [mutation,a,b,c,d] <;> exact eq_comm

theorem acknowledged_iff (edit : Edit) (parent target : String) (ctx : Context) (h : Host) :
    (mutation edit parent target ctx h).acknowledgedWrite = true ↔
    (mutation edit parent target ctx h).notice = some edit.site ∧ ctx.afterOK = true ∧ ctx.unlockOK = true := by
  cases a : ctx.ready <;> cases b : edit.changes <;> cases c : ctx.rendered with
  | none => simp [mutation,a,b,c]
  | some text =>
    cases d : (replace edit.site parent target text h).finish <;> simp [mutation,a,b,c,d]

theorem notice_publication (edit : Edit) (parent target : String) (ctx : Context) (h : Host) (s : Site)
    (seen : (mutation edit parent target ctx h).notice = some s) :
    ∃ text entropy last, ctx.rendered = some text ∧ h.entropy = some entropy ∧ last ≤ 8 ∧
    h.reply last = none ∧ (replace edit.site parent target text h).ops =
      [.mkdir parent 448,.create (tempName target entropy) text 384 "wx"] ++ renames (tempName target entropy) target last := by
  obtain ⟨_,_,text,rendered,pub,_⟩ := (notice_iff ..).mp seen
  obtain ⟨sample,i,rng,bound,done,_,ops⟩ := publish_trace _ _ _ _ _ pub
  exact ⟨text,sample,i,rendered,rng,bound,done,ops⟩

/-- Removal of the writer lock runs in a finally block. A failed removal
can reject the provider call after the new document and notification exist. -/
theorem unlock_failure_after_publication (edit : Edit) (parent target text : String) (ctx : Context) (h : Host)
    (ready : ctx.ready = true) (changes : edit.changes = true) (rendered : ctx.rendered = some text)
    (pub : (replace edit.site parent target text h).finish = .published) (release : ctx.unlockOK = false) :
    let result := mutation edit parent target ctx h
    result.file = some (replace edit.site parent target text h) ∧ result.notice = some edit.site ∧
      result.acknowledgedWrite = false := by
  simp [mutation,ready,changes,rendered,pub,release]

/-- Public projection at the provider/FS interface: expose target, mode,
order, waits, cleanup and outcome; omit only the data argument of writeFile. -/
def visibleOp : Op → Op
  | .create file _ m f => .create file "" m f
  | other => other

def visibleRun (r : Run) : Run := {r with ops := r.ops.map visibleOp}

theorem replace_private (site : Site) (parent target left right : String) (h : Host) :
    visibleRun (replace site parent target left h) = visibleRun (replace site parent target right h) := by
  cases dir : h.mkdirOK <;> cases sample : h.entropy <;> cases wrote : h.createOK <;>
    cases done : h.reply (lastAttempt h.windows h.reply tries 0) <;>
    simp [replace,replaceWithModes,visibleRun,visibleOp,cleanup,dir,sample,wrote,done]

def visibleMutation (r : Evidence) : Evidence := {r with file := r.file.map visibleRun}

theorem mutation_private (edit : Edit) (parent target left right : String) (ctx : Context) (h : Host) :
    visibleMutation (mutation edit parent target {ctx with rendered := some left} h) =
      visibleMutation (mutation edit parent target {ctx with rendered := some right} h) := by
  have same := replace_private edit.site parent target left right h
  have finished := congrArg Run.finish same
  change (replace edit.site parent target left h).finish = (replace edit.site parent target right h).finish at finished
  cases ready : ctx.ready <;> cases changes : edit.changes <;>
    simp [mutation,visibleMutation,changes,finished]
  split <;> simp [same]

end HarnessSecurity.SecretFile
