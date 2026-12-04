import FileWrite
import «FileMutationProgram.types»

namespace HarnessSecurity.FileMutation
open Pure FileWrite Escalation

/-- String operations apply to text representable by Lean String. Inputs from
    readForEdit are already LF-normalized. Preserve the observed storage style. -/
def normalize (s : String) := s.replace "\r\n" "\n"
def restore (crlf : Bool) (s : String) := if crlf then (normalize s).replace "\n" "\r\n" else s

structure Edit where
  oldText : String
  newText : String
  allMatches : Bool

def edited (e : Edit) (original : String) : Option String := do
  let old := normalize e.oldText
  guard (!old.isEmpty)
  let pieces := original.splitOn old
  let count := pieces.length - 1
  guard (count != 0 && !fmAmbiguous e.allMatches count)
  return (normalize e.newText).intercalate pieces

theorem edited_iff (request : Edit) (original result : String) :
    let old := normalize request.oldText
    let pieces := original.splitOn old
    let count := pieces.length - 1
    edited request original = some result ↔ old.isEmpty = false ∧ count ≠ 0 ∧
      (request.allMatches = true ∨ count = 1) ∧
      (normalize request.newText).intercalate pieces = result := by
  let n := (original.splitOn (normalize request.oldText)).length - 1
  change edited request original = some result ↔ _ ∧ n ≠ 0 ∧ (request.allMatches = true ∨ n = 1) ∧ _
  have gate : (n != 0 && !fmAmbiguous request.allMatches n) = true ↔
      n ≠ 0 ∧ (request.allMatches = true ∨ n = 1) := by
    cases h : request.allMatches <;> simp [fmAmbiguous]
    omega
  unfold edited
  change (do guard (!(normalize request.oldText).isEmpty); guard (n != 0 && !fmAmbiguous request.allMatches n); pure _) = some result ↔ _
  simp [guard,gate]
  split <;> simp_all
  split <;> simp_all

inductive Change | edit (request : Edit) | patch | delete
inductive Effect | put (op : FileWrite.Operation) (key content : String) | remove (key : String)
  deriving Repr, DecidableEq
inductive Status | failed | returned | sourceRemovalFailed deriving Repr, DecidableEq
structure Trace where
  effects : List Effect := []
  status : Status := .failed
  deriving Repr, DecidableEq

structure Read where
  text : String
  crlf : Bool

/-- The two checks in a move may see different filesystem observations. Lock,
    version, rendering, staging and post-publication failures are observable at
    different points. afterPublish describes the readback and outcome construction. -/
structure View where
  probe : String → Option State
  read : String → Option Read
  patched : String → String → Option String
  beforeMutation : Bool
  staged : Bool
  platform : String
  sourceHasMode : Bool
  missingOnReplace : Bool
  atomicReturned : Bool
  afterPublish : Bool
  removeReturned : Bool
  removeFsError : Bool

def fileVersion (expected : Option String) : State → Bool
  | .file v => expected.all (· == v)
  | _ => false

def ready (h : Host) (p : Policy) (initial : Target) (expected : Option String) (v : View) :
    Option Target := do
  let actual ← checked h p initial
  let state ← v.probe actual.key
  guard (fileVersion expected state)
  return actual

def putEffects (v : View) (i : Intent) (existing : Bool) (key text : String) :=
  (operations i v.platform existing v.missingOnReplace).map (fun op => Effect.put op key text)

def transform (change : Change) (v : View) (actual : Target) : Option String := do
  let r ← v.read actual.key
  let text ← match change with
    | .edit e => edited e r.text
    | .patch => v.patched actual.key r.text
    | .delete => none
  return restore r.crlf text

def single (h : Host) (p : Policy) (initial : Target) (expected : Option String)
    (v : View) (change : Change) : Trace := Id.run do
  let some actual := ready h p initial expected v | return {}
  match change with
  | .delete =>
    if !v.beforeMutation then return {}
    return ⟨[.remove actual.key],if v.removeReturned then .returned else .failed⟩
  | other =>
    let some text := transform other v actual | return {}
    if !v.staged then return {}
    return ⟨putEffects v .unconditional v.sourceHasMode actual.key text,
      if v.atomicReturned && v.afterPublish then .returned else .failed⟩

theorem ready_iff (h : Host) (p : Policy) (initial actual : Target) (expected : Option String) (v : View) :
    ready h p initial expected v = some actual ↔ checked h p initial = some actual ∧
      ∃ ver, v.probe actual.key = some (.file ver) ∧ (∀ w, expected = some w → w = ver) := by
  cases ht : checked h p initial with
  | none => simp [ready,ht]
  | some t =>
    cases hs : v.probe t.key with
    | none => simp [ready,ht,hs]; grind
    | some s =>
      cases s <;> cases expected <;> simp [ready,ht,hs,fileVersion,guard] <;> grind

def Effect.key : Effect → String
  | .put _ k _ | .remove k => k

private theorem put_key (v : View) (i : Intent) (existing : Bool) (key text : String) (e : Effect)
    (mem : e ∈ putEffects v i existing key text) :
    ∃ op, e = .put op key text := by
  obtain ⟨op,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨op,rfl⟩

theorem single_effect_bound (h : Host) (p : Policy) (initial : Target) (expected : Option String)
    (v : View) (change : Change) (e : Effect) (mem : e ∈ (single h p initial expected v change).effects) :
    ∃ actual, ready h p initial expected v = some actual ∧ e.key = actual.key ∧
      ((change = .delete ∧ e = .remove actual.key) ∨
        ∃ op text, transform change v actual = some text ∧ e = .put op actual.key text) := by
  cases hr : ready h p initial expected v with
  | none => simp [single,hr] at mem
  | some actual =>
    refine ⟨actual,rfl,?_⟩
    cases change with
    | delete =>
      cases hb : v.beforeMutation <;> simp [single,hr,hb] at mem
      subst e
      exact ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
    | edit req | patch =>
      all_goals
        first | generalize ht : transform (.edit req) v actual = ans
              | generalize ht : transform .patch v actual = ans
        cases ans with
        | none => simp [single,hr,ht] at mem
        | some text =>
          cases hb : v.staged <;> simp [single,hr,ht,hb] at mem
          obtain ⟨op,rfl⟩ := put_key _ _ _ _ _ _ mem
          exact ⟨rfl,Or.inr ⟨op,text,rfl,rfl⟩⟩

structure Move where
  src : Target
  dst : Target
  expected : Option String
  destinationIntent : Intent
  hasPatch : Bool

structure Pair where
  src : Target
  dst : Target
  destinationState : State

def moveReady (a b : Host) (p : Policy) (m : Move) (v : View) : Option Pair := do
  let src ← checked a p m.src
  let dst ← checked b p m.dst
  guard (!fmSameKey src.key dst.key)
  let state ← v.probe src.key
  guard (fileVersion m.expected state)
  let destState ← v.probe dst.key
  guard (compatible m.destinationIntent destState)
  return ⟨src,dst,destState⟩

def moveContent (m : Move) (v : View) (t : Pair) : Option String := do
  let r ← v.read t.src.key
  let text ← if m.hasPatch then v.patched t.src.key r.text else some r.text
  return restore r.crlf text

def finishMove (v : View) (m : Move) (t : Pair) (text : String) : Trace :=
  let puts := putEffects v m.destinationIntent (t.destinationState matches .file _) t.dst.key text
  if v.atomicReturned && v.afterPublish then
    ⟨puts ++ [.remove t.src.key], if v.removeReturned then .returned else if v.removeFsError then .sourceRemovalFailed else .failed⟩
  else ⟨puts,.failed⟩

def move (a b : Host) (p : Policy) (m : Move) (v : View) : Trace := Id.run do
  let some pair := moveReady a b p m v | return {}
  let some text := moveContent m v pair | return {}
  if !(v.beforeMutation && v.staged) then return {}
  return finishMove v m pair text

theorem move_ready_iff (a b : Host) (p : Policy) (m : Move) (v : View) (t : Pair) :
    moveReady a b p m v = some t ↔
      checked a p m.src = some t.src ∧ checked b p m.dst = some t.dst ∧ t.src.key ≠ t.dst.key ∧
      (∃ s, v.probe t.src.key = some s ∧ fileVersion m.expected s = true) ∧
      v.probe t.dst.key = some t.destinationState ∧ compatible m.destinationIntent t.destinationState = true := by
  rcases t with ⟨s,d,k⟩
  simp [moveReady,Option.bind_eq_some_iff,guard,fmSameKey]
  grind

/-- Recover both checked targets, in-lock version gates and individual
    attempts even when the operation subsequently failed. -/
theorem move_effect_trace (a b : Host) (p : Policy) (m : Move) (v : View) (e : Effect)
    (occurs : e ∈ (move a b p m v).effects) :
    ∃ t text, moveReady a b p m v = some t ∧ moveContent m v t = some text ∧
      v.beforeMutation = true ∧ v.staged = true ∧
      ((∃ op, e = .put op t.dst.key text) ∨
       (e = .remove t.src.key ∧ v.atomicReturned = true ∧ v.afterPublish = true ∧
        (move a b p m v).effects =
          putEffects v m.destinationIntent (t.destinationState matches .file _) t.dst.key text ++ [.remove t.src.key])) := by
  cases hr : moveReady a b p m v with
  | none => simp [move,hr] at occurs
  | some t =>
    cases hc : moveContent m v t with
    | none => simp [move,hr,hc] at occurs
    | some text =>
      by_cases pre : (v.beforeMutation && v.staged) = true
      · refine ⟨t,text,rfl,hc,(Bool.and_eq_true_iff.mp pre).1,(Bool.and_eq_true_iff.mp pre).2,?_⟩
        by_cases done : (v.atomicReturned && v.afterPublish) = true
        · simp [move,hr,hc,pre,finishMove,done] at occurs
          rcases occurs with mem | equal
          · exact Or.inl (put_key _ _ _ _ _ _ mem)
          · exact Or.inr ⟨equal,(Bool.and_eq_true_iff.mp done).1,(Bool.and_eq_true_iff.mp done).2,
              by simp [move,hr,hc,pre,finishMove,done]⟩
        · exact Or.inl (put_key _ _ _ _ _ _ (by simpa [move,hr,hc,pre,finishMove,done] using occurs))
      · simp [move,hr,hc,pre] at occurs

theorem source_removal_failure_iff (a b : Host) (p : Policy) (m : Move) (v : View) :
    (move a b p m v).status = .sourceRemovalFailed ↔
      (∃ t text, moveReady a b p m v = some t ∧ moveContent m v t = some text) ∧
      v.beforeMutation = true ∧ v.staged = true ∧ v.atomicReturned = true ∧ v.afterPublish = true ∧
      v.removeReturned = false ∧ v.removeFsError = true := by
  cases hr : moveReady a b p m v with
  | none => simp [move,hr]
  | some t =>
    cases hc : moveContent m v t with
    | none => simp [move,hr,hc]
    | some text =>
      by_cases pre : (v.beforeMutation && v.staged) = true
      · by_cases committed : (v.atomicReturned && v.afterPublish) = true
        · cases removed : v.removeReturned <;> cases classified : v.removeFsError <;>
            simp_all [move,finishMove]
        · simp [move,hr,hc,pre,finishMove,committed]
          grind
      · simp [move,hr,hc,pre]
        grind

/-- Host observations from the actual check of this endpoint, including
    dynamic resolution and the root inode lookup. -/
def Authorized (h : Host) (pv : PathView) (p : Policy) (initial actual : Target) : Prop :=
  (p.mode = "danger-full-access" ∧ actual = initial) ∨
  (p.mode = "workspace-write" ∧ h.resolve initial.display = some actual ∧
   ∃ root, listedRoot h p root ∧ (lexical pv actual.key root = true ∨
     ∃ id, pv.rootStat root = some (some id) ∧ AncestorHit pv root id actual.key))

theorem checked_endpoint (h : Host) (pv : PathView) (budget : Nat) (p : Policy) (initial actual : Target)
    (ok : checked {h with under := containsPath pv budget} p initial = some actual) :
    Authorized h pv p initial actual := by
  rcases checked_authority _ _ _ _ ok with full | ⟨mode,fresh,rs,r,hr,mem,allow⟩
  · exact Or.inl full
  · exact Or.inr ⟨mode,fresh,r,root_origin _ _ _ _ hr mem,(path_allowed_iff ..).1 ⟨budget,allow⟩⟩

theorem single_authorized (h : Host) (pv : PathView) (n : Nat) (p : Policy)
    (initial : Target) (version : Option String) (v : View) (change : Change) (e : Effect)
    (hit : e ∈ (single {h with under := containsPath pv n} p initial version v change).effects) :
    ∃ actual, Authorized h pv p initial actual ∧ e.key = actual.key ∧
      (∃ current, v.probe actual.key = some (.file current) ∧
        (∀ required, version = some required → required = current)) := by
  obtain ⟨actual,hr,path,_⟩ := single_effect_bound _ _ _ _ _ _ _ hit
  obtain ⟨ok,current⟩ := (ready_iff ..).1 hr
  exact ⟨actual,checked_endpoint _ _ _ _ _ _ ok,path,current⟩

theorem move_both_authorized (a b : Host) (av bv : PathView) (n k : Nat) (p : Policy) (m : Move)
    (v : View) (e : Effect)
    (hit : e ∈ (move {a with under := containsPath av n} {b with under := containsPath bv k} p m v).effects) :
    ∃ s d, Authorized a av p m.src s ∧ Authorized b bv p m.dst d ∧ s.key ≠ d.key ∧
      ((∃ op text, e = .put op d.key text) ∨ e = .remove s.key) := by
  obtain ⟨t,text,hr,_,_,_,effect⟩ := move_effect_trace _ _ _ _ _ _ hit
  obtain ⟨src,dst,distinct,_⟩ := (move_ready_iff ..).1 hr
  refine ⟨t.src,t.dst,checked_endpoint _ _ _ _ _ _ src,checked_endpoint _ _ _ _ _ _ dst,distinct,?_⟩
  rcases effect with ⟨op,how⟩ | ⟨how,_⟩
  · exact Or.inl ⟨op,text,how⟩
  · exact Or.inr how

/-- For a validated tool body, the first resolver receives the actor and raw
    path. The intent hook may fail, return no guard, or supply a version.
    The sandbox then independently re-resolves the selected target's display. -/
structure EditRequest where
  agent : Option Nat
  id : String
  path : String
  request : Edit
  escalation : Args

structure ToolInputs where
  initial : Option Nat → String → Option Target
  intent : Option Nat → Target → Option (Option String)

structure ActiveEdit where
  policy : Policy
  initial : Target
  version : Option String

def activate (preset : String) (request : EditRequest) (input : ToolInputs)
    (base : Policy) (d : Decision) (log : List Event) : Option ActiveEdit := do
  guard (fmStockEdit preset)
  let c : Call := ⟨request.agent,"edit",request.id⟩
  let p ← (fromHistory .file base c request.escalation d log).output
  let target ← input.initial request.agent request.path
  let version ← input.intent request.agent target
  return ⟨p,target,version⟩

def editCall (preset : String) (request : EditRequest) (input : ToolInputs)
    (base : Policy) (d : Decision) (log : List Event) (h : Host) (v : View) : Trace :=
  (activate preset request input base d log).elim {} fun a =>
    single h a.policy a.initial a.version v (.edit request.request)

theorem activation_iff (preset : String) (req : EditRequest) (input : ToolInputs)
    (base : Policy) (d : Decision) (log : List Event) (a : ActiveEdit) :
    activate preset req input base d log = some a ↔
      (preset = "standard" ∨ preset = "ptc" ∨ preset = "cordis") ∧
      (fromHistory .file base ⟨req.agent,"edit",req.id⟩ req.escalation d log).output = some a.policy ∧
      input.initial req.agent req.path = some a.initial ∧ input.intent req.agent a.initial = some a.version := by
  rcases a with ⟨p,t,ver⟩
  simp [activate,fmStockEdit,Option.bind_eq_some_iff,guard]
  grind

theorem edit_call_authorized (preset : String) (req : EditRequest) (input : ToolInputs)
    (base : Policy) (d : Decision) (log : List Event) (h : Host) (pv : PathView) (n : Nat)
    (v : View) (e : Effect)
    (hit : e ∈ (editCall preset req input base d log {h with under := containsPath pv n} v).effects) :
    ∃ a actual op bytes, activate preset req input base d log = some a ∧
      Authorized h pv a.policy a.initial actual ∧
      (∃ current, v.probe actual.key = some (.file current) ∧
        (∀ guardVersion, a.version = some guardVersion → guardVersion = current)) ∧
      transform (.edit req.request) v actual = some bytes ∧ e = .put op actual.key bytes := by
  cases ha : activate preset req input base d log with
  | none => simp [editCall,ha] at hit
  | some a =>
    simp [editCall,ha] at hit
    obtain ⟨actual,hr,_,effect⟩ := single_effect_bound _ _ _ _ _ _ _ hit
    obtain ⟨checkedTarget,version⟩ := (ready_iff ..).1 hr
    rcases effect with ⟨impossible,_⟩ | ⟨op,bytes,content,put⟩
    · cases impossible
    · exact ⟨a,actual,op,bytes,rfl,checked_endpoint _ _ _ _ _ _ checkedTarget,version,content,put⟩

theorem edit_call_widening (preset : String) (req : EditRequest) (input : ToolInputs)
    (base : Policy) (d : Decision) (log : List Event) (a : ActiveEdit)
    (active : activate preset req input base d log = some a) :
    let c : Call := ⟨req.agent,"edit",req.id⟩
    let s := savedFor c log
    a.policy.mode ≠ s.mode.getD base.mode →
      ∃ why, req.escalation.desired = some a.policy.mode ∧
        req.escalation.justification = some why ∧
        admitted c {d with policy := s.policy.getD d.policy} ∧
        (fromHistory .file base c req.escalation d log).asked = some (question c a.policy.mode why) ∧
        a.policy.workspaceRoot = base.workspaceRoot ∧ a.policy.extra = base.extra ∧
        a.policy.sessionId = base.sessionId := by
  intro c s wider
  have out := ((activation_iff ..).1 active).2.1
  obtain ⟨why,mode,whyEq,_,_,grant,asked,root,extra,session⟩ :=
    changed_requires_approval .file {base with mode := s.mode.getD base.mode} c req.escalation
      {d with policy := s.policy.getD d.policy} a.policy out wider
  exact ⟨why,mode,whyEq,grant,asked,root,extra,session⟩

end HarnessSecurity.FileMutation
