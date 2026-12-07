import ShellProfiles
import PtyAllocation
import PtyArgRefinement
import PtyPolicySource

namespace HarnessSecurity.PtyProvider

/-- All session-indexed inputs use the JS Session object, independent of its public ID. -/
structure SessionPolicy where
  defaultMode : String
  defaultRoot : String
  configured : Option (List String)
  publicId : Nat → String
  overrideOf : Nat → Option String
  cwd : Nat → Option String
  header : Nat → Option String
  registrations : Nat → Option (List String)
  absolute : String → Bool

def resolve (s : SessionPolicy) (sid : Nat) : Option Escalation.Policy := do
  let extra ← PtyPolicySource.extras s.absolute s.configured (s.registrations sid)
  let root ← PtyPolicySource.root s.absolute s.defaultRoot (s.cwd sid) (s.header sid)
  return ⟨(s.overrideOf sid).getD s.defaultMode,root,extra,some (s.publicId sid)⟩

theorem policy_origin (s : SessionPolicy) (sid : Nat) (p : Escalation.Policy)
    (resolved : resolve s sid = some p) :
    p.mode = (s.overrideOf sid).getD s.defaultMode ∧ p.sessionId = some (s.publicId sid) ∧
    p.workspaceRoot = (s.cwd sid).getD ((s.header sid).getD s.defaultRoot) ∧
    ∀ dir ∈ p.extra.getD [], dir ∈ s.configured.getD [] ∨ dir ∈ (s.registrations sid).getD [] := by
  obtain ⟨extra,extras,rest⟩ := Option.bind_eq_some_iff.mp resolved
  obtain ⟨root,found,ret⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj ret
  refine ⟨rfl,rfl,?_,?_⟩
  · cases current : s.cwd sid <;> cases original : s.header sid <;>
      simp [PtyPolicySource.root,current,original] at found ⊢ <;> simp_all
  · cases reg : s.registrations sid with
    | none => simp [PtyPolicySource.extras,reg] at extras; subst extra; simp
    | some xs =>
      simp only [PtyPolicySource.extras,reg] at extras
      split at extras
      · cases extras; simp
      · split at extras
        · cases extras; simp
        · cases extras

/-- History records just the completed or attempted selections on the same
    provider instance, in JS order. A thrown probe leaves an empty cache. -/
def cached (platform : String) (past : List ShellLaunch.Probe) :=
  past.foldl (fun c probe => ShellLaunch.select platform probe c) none

private theorem select_valid (platform : String) (probe : ShellLaunch.Probe) (c : ShellLaunch.Cache)
    (valid : ShellLaunch.validCache platform c) :
    ShellLaunch.validCache platform (ShellLaunch.select platform probe c) := by
  cases c with
  | none => exact fun b eq => ShellLaunch.chosen_platform platform probe b eq
  | some old => exact valid

theorem cached_origin (platform : String) (past : List ShellLaunch.Probe) :
    ShellLaunch.validCache platform (cached platform past) := by
  have go (c : ShellLaunch.Cache) (ok : ShellLaunch.validCache platform c) :
      ShellLaunch.validCache platform (past.foldl (fun acc probe => ShellLaunch.select platform probe acc) c) := by
    induction past generalizing c with
    | nil => exact ok
    | cons a rest ih => exact ih _ (select_valid platform a c ok)
  exact go none (by simp [ShellLaunch.validCache])

structure Local where
  platform : String
  resources : ShellProfiles.Resources
  past : List ShellLaunch.Probe
  now : ShellLaunch.Probe
  liveSignal : Nat → Bool

def effective (localHost : Local) (p : Escalation.Policy) : Escalation.Policy :=
  {p with workspaceRoot := localHost.resources.fs.canonical p.workspaceRoot}

def verdict (l : Local) := ShellLaunch.select l.platform l.now (cached l.platform l.past)

def confine (l : Local) (p : Escalation.Policy) (sig : Nat) (argv : List String) : Option (List String) := do
  guard (l.liveSignal sig)
  let selected ← verdict l
  let b ← selected
  let profile ← ShellProfiles.prefixFor l.resources b (effective l p)
  return ShellLaunchData.wrap profile argv

theorem wrapper (l : Local) (p : Escalation.Policy) (sig : Nat) (argv output : List String)
    (sent : confine l p sig argv = some output) :
    l.liveSignal sig = true ∧ ∃ b profile, verdict l = some (some b) ∧
      b.runner ∈ ShellLaunchData.chain l.platform ∧
      ShellProfiles.prefixFor l.resources b (effective l p) = some profile ∧
      output = profile ++ ["--"] ++ argv := by
  obtain ⟨_,live,rest⟩ := Option.bind_eq_some_iff.mp sent
  obtain ⟨v,selected,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨b,found,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨args,compiled,ret⟩ := Option.bind_eq_some_iff.mp rest
  subst v
  exact ⟨by simpa [guard] using live,b,args,selected,
    select_valid _ _ _ (cached_origin _ _) _ selected,compiled,(Option.some.inj ret).symm⟩

/-- For one occurrence the opaque policy fields supplied to the terminal
    interface represent this resolved record. Only its mode is restated by
    the caller's object spread. The actual session id inside p is preserved. -/
def specialize (h : PtyLaunch.Host) (l : Local) (session : Nat) (p : Escalation.Policy) : PtyLaunch.Host :=
  {h with
    policy := fun _ => ⟨p.mode,session⟩
    confine := some fun argv value sig => confine l {p with mode := value.mode} sig argv}

def finalCall (win : Bool) (actor ctx native ptc : Nat) (calls : List ExecutorEntry.Call) (i : Nat)
    (gate : String) (q : Approval.Question) (st : Approval.Stages) (f : ExecutorEntry.Call → PtyLaunch.Frame)
    (s : SessionPolicy) (l : Local) (h : PtyLaunch.Host) (scope : Option PtyAllocation.Scope) (ready : Bool) := do
  let p ← resolve s (h.session actor)
  PtyAllocation.finalCall win actor ctx native ptc calls i gate q st f
    (specialize h l (h.session actor) p) scope ready

theorem slot_provider (win : Bool) (actor ctx native ptc : Nat) (calls : List ExecutorEntry.Call) (i : Nat)
    (gate : String) (q : Approval.Question) (st : Approval.Stages) (f : ExecutorEntry.Call → PtyLaunch.Frame)
    (s : SessionPolicy) (l : Local) (h : PtyLaunch.Host) (scope : Option PtyAllocation.Scope) (ready : Bool)
    (a : PtyAllocation.Allocation)
    (sent : finalCall win actor ctx native ptc calls i gate q st f s l h scope ready = some a) :
    (gate = "allow" ∨ gate = "ask" ∧ Approval.accepted q) ∧ Approval.runnable st ∧
    ∃ p slot r, resolve s (h.session actor) = some p ∧ calls[i]? = some slot ∧
      slot.name = (if win then "pwsh" else "bash") ∧ h.registered (h.publicId actor) = some actor ∧
      h.ensureCwd actor = some r.cwd ∧ PtyAllocation.allocate r scope ready = some a ∧
      ((p.mode = PtyLaunchSource.unrestricted ∧ r.argv = (f slot).exe :: (f slot).args) ∨
       (p.mode ≠ PtyLaunchSource.unrestricted ∧ ∃ b profile, verdict l = some (some b) ∧
         b.runner ∈ ShellLaunchData.chain l.platform ∧
         ShellProfiles.prefixFor l.resources b (effective l p) = some profile ∧
         r.argv = profile ++ ["--"] ++ (f slot).exe :: (f slot).args)) := by
  obtain ⟨p,resolved,allocated⟩ := Option.bind_eq_some_iff.mp sent
  obtain ⟨policy,stages,slot,r,idx,name,res,alloc⟩ := PtyAllocation.slot_allocation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ allocated
  obtain ⟨owner,_,cwd,_,_,direct | limited⟩ := res
  · exact ⟨policy,stages,p,slot,r,resolved,idx,name,owner,cwd,alloc,Or.inl direct⟩
  · obtain ⟨fn,lookup,out⟩ := limited.2
    cases Option.some.inj lookup
    obtain ⟨_,b,profile,v,chain,compiled,argv⟩ := wrapper _ _ _ _ _ out
    exact ⟨policy,stages,p,slot,r,resolved,idx,name,owner,cwd,alloc,Or.inr ⟨limited.1,b,profile,v,chain,compiled,argv⟩⟩

/-- Stock base bundle without an environment or session mode override. If the
    allocator was reached, it received the confined shell selected for this slot. -/
theorem base_allocation (win : Bool) (actor ctx native ptc : Nat) (calls : List ExecutorEntry.Call) (i : Nat)
    (gate : String) (q : Approval.Question) (st : Approval.Stages) (f : ExecutorEntry.Call → PtyLaunch.Frame)
    (s : SessionPolicy) (l : Local) (h : PtyLaunch.Host) (scope : Option PtyAllocation.Scope) (ready : Bool)
    (a : PtyAllocation.Allocation) (base : s.defaultMode = PtyPolicySource.baseMode)
    (fresh : s.overrideOf (h.session actor) = none)
    (sent : finalCall win actor ctx native ptc calls i gate q st f s l h scope ready = some a) :
    (gate = "allow" ∨ gate = "ask" ∧ Approval.accepted q) ∧ Approval.runnable st ∧
    ∃ (slot : ExecutorEntry.Call) (p : Escalation.Policy) (r : PtyLaunch.Request) (b : ShellLaunch.Backend) (profile : List String),
      calls[i]? = some slot ∧ slot.name = (if win then "pwsh" else "bash") ∧
      h.registered (h.publicId actor) = some actor ∧ h.ensureCwd actor = some r.cwd ∧
      resolve s (h.session actor) = some p ∧ p.mode = "workspace-write" ∧
      p.sessionId = some (s.publicId (h.session actor)) ∧
      p.workspaceRoot = (s.cwd (h.session actor)).getD ((s.header (h.session actor)).getD s.defaultRoot) ∧
      verdict l = some (some b) ∧ b.runner ∈ ShellLaunchData.chain l.platform ∧
      ShellProfiles.prefixFor l.resources b (effective l p) = some profile ∧
      r.argv = profile ++ ["--"] ++ (f slot).exe :: (f slot).args ∧
      PtyAllocation.allocate r scope ready = some a := by
  obtain ⟨authorized,stages,p,slot,r,resolved,idx,name,owner,cwd,allocated,branch⟩ :=
    slot_provider _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sent
  obtain ⟨mode,session,root,_⟩ := policy_origin _ _ _ resolved
  have stock : p.mode = "workspace-write" := by simpa [fresh,base,PtyPolicySource.baseMode] using mode
  obtain direct | ⟨_,b,profile,v,chain,compiled,argv⟩ := branch
  · simp [stock,PtyLaunchSource.unrestricted] at direct
  · exact ⟨authorized,stages,slot,p,r,b,profile,idx,name,owner,cwd,resolved,stock,session,root,
      v,chain,compiled,argv,allocated⟩

/-- Evaluate the extracted spawnArgv function body at the allocation site.
    The request used by the native adapter receives its exact return value. -/
theorem translated_allocation (win : Bool) (actor ctx native ptc : Nat) (calls : List ExecutorEntry.Call)
    (i : Nat) (gate : String) (q : Approval.Question) (st : Approval.Stages)
    (f : ExecutorEntry.Call → PtyLaunch.Frame) (s : SessionPolicy) (l : Local) (h : PtyLaunch.Host)
    (scope : Option PtyAllocation.Scope) (ready : Bool) (a : PtyAllocation.Allocation)
    (sent : finalCall win actor ctx native ptc calls i gate q st f s l h scope ready = some a) :
    ∃ (p : Escalation.Policy) (slot : ExecutorEntry.Call) (r : PtyLaunch.Request),
      resolve s (h.session actor) = some p ∧ calls[i]? = some slot ∧
      PtyAllocation.allocate r scope ready = some a ∧
      let current := specialize h l (h.session actor) p
      let frame := f slot
      let env : PtyArgSemantics.Env := ⟨frame.exe,frame.args,current.policy (current.session actor),
        frame.signal,fun name => if name = "sandbox" then current.confine else none⟩
      (PtyArgSemantics.run env PtyArgSemantics.program).2.value = some r.argv := by
  obtain ⟨p,resolved,allocated⟩ := Option.bind_eq_some_iff.mp sent
  obtain ⟨r,model,alloc⟩ := Option.bind_eq_some_iff.mp allocated
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp model
  obtain ⟨slot,pos,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,launched⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨p,slot,r,resolved,pos,alloc,PtyArgRefinement.issued_argv _ _ _ _ launched⟩

theorem owned_directory (s : SessionPolicy) (sid : Nat) (p : Escalation.Policy) (l : Local)
    (roots : List String) (x : String) (resolved : resolve s sid = some p)
    (grants : ShellProfiles.owned l.resources.fs (effective l p) = some roots) (member : x ∈ roots) :
    x = l.resources.fs.canonical (effective l p).workspaceRoot ∨ ∃ dir,
      (dir ∈ s.configured.getD [] ∨ dir ∈ (s.registrations sid).getD []) ∧
      l.resources.fs.additional dir = some x := by
  obtain root | ⟨dir,mem,checked⟩ := (ShellProfiles.owned_origin _ _ _ _ grants member).2
  · exact Or.inl root
  · exact Or.inr ⟨dir,(policy_origin _ _ _ resolved).2.2.2 _ mem,checked⟩

end HarnessSecurity.PtyProvider
