import PtyLaunchSource
import PtyMode
import ExecutorEntry

namespace HarnessSecurity.PtyLaunch
open PtyLaunchSource

/-- Owner and registry entries are object identities. Fields and signal are
    identities for the other effective policy fields and combined signal. -/
structure Host where
  registered : Nat → Option Nat
  disposed : Nat → Bool
  publicId : Nat → Nat
  session : Nat → Nat
  policy : Nat → Policy
  ensureCwd : Nat → Option String
  confine : Option (List String → Policy → Nat → Option (List String))

structure Frame where
  stock : Bool
  cacheMiss : Bool
  backendSelected : Bool
  beforeResolve : Bool
  afterConfine : Bool
  signal : Nat
  exe : String
  args : List String

structure Request where
  argv : List String
  cwd : String
  signal : Nat
  deriving DecidableEq, Repr

/-- Stop at the call to subprocess.spawnTerminal. Backend startup may later
    fail. The tool's ensureCwd supplied a defined cwd, including an empty string. -/
def launch (h : Host) (actor : Nat) (f : Frame) : Option Request := do
  guard (f.stock && f.cacheMiss)
  let cwd ← h.ensureCwd actor
  guard (!h.disposed actor && h.registered (h.publicId actor) == some actor &&
    f.backendSelected && f.beforeResolve)
  let argv ← arguments (h.policy (h.session actor)) f.exe f.args f.signal h.confine
  guard (f.afterConfine && !argv.isEmpty)
  return ⟨argv,cwd,f.signal⟩

def resource (h : Host) (actor : Nat) (f : Frame) (r : Request) : Prop :=
  let p := h.policy (h.session actor)
  h.registered (h.publicId actor) = some actor ∧ h.disposed actor = false ∧
  h.ensureCwd actor = some r.cwd ∧ r.signal = f.signal ∧ r.argv ≠ [] ∧
  ((p.mode = unrestricted ∧ r.argv = f.exe :: f.args) ∨
    (p.mode ≠ unrestricted ∧ ∃ sandbox, h.confine = some sandbox ∧
      sandbox (f.exe :: f.args) p f.signal = some r.argv))

theorem effective_resource (h : Host) (actor : Nat) (f : Frame) (r : Request)
    (sent : launch h actor f = some r) : resource h actor f r := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp sent
  obtain ⟨cwd,dir,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,checked,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨argv,args,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,guarded,ret⟩ := Option.bind_eq_some_iff.mp rest
  have auth : h.disposed actor = false ∧ h.registered (h.publicId actor) = some actor ∧
      f.backendSelected = true ∧ f.beforeResolve = true := by simpa [guard,and_assoc] using checked
  have ready : f.afterConfine = true ∧ argv ≠ [] := by simpa [guard] using guarded
  cases Option.some.inj ret
  refine ⟨auth.2.1,auth.1,dir,rfl,ready.2,?_⟩
  by_cases direct : (h.policy (h.session actor)).mode = unrestricted
  · exact Or.inl ⟨direct,by simpa [arguments,direct] using args.symm⟩
  · exact Or.inr ⟨direct,Option.bind_eq_some_iff.mp (by simpa [arguments,direct] using args)⟩

def fromModel (win : Bool) (actor scope native ptc : Nat) (calls : List ExecutorEntry.Call) (i : Nat)
    (gate : String) (q : Approval.Question) (st : Approval.Stages)
    (frame : ExecutorEntry.Call → Frame) (h : Host) := do
  let _ ← ExecutorEntry.rootBody (ExecutorEntry.stock "minimal" scope native ptc) [actor,scope] calls i gate q st
  let slot ← calls[i]?
  guard (slot.name == (if win then "pwsh" else "bash"))
  launch h actor (frame slot)

theorem slot_resource (win : Bool) (actor scope native ptc : Nat) (calls : List ExecutorEntry.Call) (i : Nat)
    (gate : String) (q : Approval.Question) (st : Approval.Stages)
    (frame : ExecutorEntry.Call → Frame) (h : Host) (r : Request)
    (sent : fromModel win actor scope native ptc calls i gate q st frame h = some r) :
    (calls.map ExecutorEntry.Call.id).Nodup ∧
    (gate = "allow" ∨ gate = "ask" ∧ Approval.accepted q) ∧ Approval.runnable st ∧
    ∃ slot, calls[i]? = some slot ∧ slot.name = (if win then "pwsh" else "bash") ∧
      resource h actor (frame slot) r := by
  obtain ⟨_,entry,rest⟩ := Option.bind_eq_some_iff.mp sent
  obtain ⟨slot,pos,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,named,issued⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨ids,_,_,decision,canRun⟩ := (ExecutorEntry.public_body_iff ..).mp entry
  exact ⟨ids,decision,canRun,slot,pos,by simpa [guard] using named,effective_resource _ _ _ _ issued⟩

/-- Link the current owner-session mode back through any finite sequence
    of journal appends covered by the installed terminal fence. -/
theorem restricted_from_history (h : Host) (actor : Nat) (f : Frame) (r : Request)
    (fence : PtyMode.Fence) (initial : Option String) (prior : List PtyMode.Event)
    (xs : List PtyMode.Publication) (sameOwner : fence.owner = actor)
    (sameSession : fence.session = h.session actor)
    (live : ∀ p ∈ xs, (PtyMode.sample fence p).activity = true)
    (sampled : (h.policy fence.session).mode =
      (PtyMode.fold initial (PtyMode.history fence initial prior xs)).getD fence.fallback)
    (restricted : (PtyMode.fold initial prior).getD fence.fallback ≠ unrestricted)
    (sent : launch h fence.owner f = some r) :
    ∃ sandbox, h.confine = some sandbox ∧
      sandbox (f.exe :: f.args) (h.policy (h.session actor)) f.signal = some r.argv := by
  rw [sameOwner] at sent
  have mode := sampled.trans (PtyMode.while_terminal_live fence initial prior xs live)
  rw [sameSession] at mode
  obtain ⟨_,_,_,_,_,direct | conf⟩ := effective_resource h actor f r sent
  · exact False.elim (restricted (mode.symm.trans direct.1))
  · exact conf.2

end HarnessSecurity.PtyLaunch
