import ImageRegistration
import P1Verdict
import WriteInputSource
import PtyProvider

namespace HarnessSecurity.P1WriteDispatch
open ImageRegistration P1Verdict ApprovedWrite FileWrite

/-- A successful native lookup in either selection mode has a registration site.
    Failure to classify the winner cannot erase a native body from this slice. -/
theorem dispatch_tagged (r : Registry) (s : Selection) (name : String) (id : StepAdmission.Identity) :
    dispatch r s name = some id ↔ ∃ site, selected r s name = some (id,site) := by
  constructor
  · intro hit
    obtain ⟨n,site,v,_,row,same,_⟩ := selected_install r s name id (native_dispatch_eq r s name ▸ hit)
    exact ⟨site,by simp [selected,hit,same,row]⟩
  · rintro ⟨site,tag⟩
    cases found : dispatch r s name with
    | none => simp [selected,found] at tag
    | some other =>
      obtain ⟨i,first,rest⟩ := Option.bind_eq_some_iff.mp tag
      rw [found] at first
      cases Option.some.inj first
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp rest
      exact congrArg some (congrArg Prod.fst (Option.some.inj last))

structure Slot where
  registry : Registry
  selection : Selection
  scope : Nat
  native : Nat
  ptc : Nat
  index : Nat
  calls : List ExecutorEntry.Call
  gate : String
  question : Approval.Question
  stages : Approval.Stages

def Slot.root (x : Slot) := ExecutorEntry.rootBody
  (ExecutorEntry.stock WebDefaultAgent.preset x.scope x.native x.ptc)
  [x.registry.actor,x.scope] x.calls x.index x.gate x.question x.stages

structure Body where
  call : ExecutorEntry.Call
  definition : StepAdmission.Identity
  site : Site

/-- Keep the winning site's identity, including registrations from other
    plugins and non-write tools. Resource classification is a later step. -/
def body (x : Slot) : Option Body := do
  let _ ← x.root
  let c ← x.calls[x.index]?
  let (id,site) ← selected x.registry x.selection c.name
  return ⟨c,id,site⟩

def admitted (x : Slot) (b : Body) : Prop :=
  (x.calls.map ExecutorEntry.Call.id).Nodup ∧ x.calls[x.index]? = some b.call ∧
  (x.gate = "allow" ∨ x.gate = "ask" ∧ Approval.accepted x.question) ∧ Approval.runnable x.stages ∧
  ∃ n v layer, x.registry.log[n]? = some (b.site,.install v) ∧
    b.definition = ⟨v.entry.definition,some n⟩ ∧ v.name = b.call.name ∧ v.checks.accepts = true ∧
    x.registry.scopeFor v.context = layer ∧
    (layer = some x.registry.actor ∨ layer = none ∨ ∃ p ∈ x.registry.ancestors, layer = some p.1)

theorem body_authorized (x : Slot) (b : Body) (entered : body x = some b) : admitted x b := by
  obtain ⟨p,root,rest⟩ := Option.bind_eq_some_iff.mp entered
  obtain ⟨c,position,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨id,site⟩,winner,ret⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj ret
  obtain ⟨unique,_,_,gate,stages⟩ := (ExecutorEntry.public_body_iff ..).mp root
  exact ⟨unique,position,gate,stages,selected_origin _ _ _ _ _ winner⟩

/-- The decoder receives the selected batch slot and returns its parsed arguments;
    an argument error permits body entry but cannot publish. External providers
    have separate resource traces. -/
def stockWrites (x : Slot) (raw : ExecutorEntry.Call → WriteInputSource.Fields) (trim : String → String) (host : Body → Run) :
    List (Event Body Attempt) := Id.run do
  let some b := body x | return []
  if b.call.name != "write" || decide (b.site ≠ .fs) then return []
  let issued := (WriteInputSource.parse trim (raw b.call)).toList.flatMap fun args => Dsh.publishAttempts args (host b)
  return .body b :: issued.map (.handoff b)

def stockOrigin (x : Slot) (b : Body) : Prop :=
  ∃ mounted reached binding,
    WebFsSurface.Change.fs mounted reached binding ∈ x.registry.changes ∧ reached "write" = true ∧
    ∃ n, x.registry.log[n]? = some (.fs,.install (WebFsSurface.install "write" (binding "write"))) ∧
      b.definition = ⟨(binding "write").entry.definition,some n⟩

theorem write_verdict (x : Slot) (raw : ExecutorEntry.Call → WriteInputSource.Fields) (trim : String → String) (host : Body → Run) :
    Holds ⟨fun b => admitted x b ∧ b.call.name = "write" ∧ stockOrigin x b,
      ¬ ((x.gate = "allow" ∨ x.gate = "ask" ∧ Approval.accepted x.question) ∧ Approval.runnable x.stages),
      fun b a => trim (raw b.call).file_path ≠ "" ∧
        Dsh.resourceScope (host b) ⟨(raw b.call).file_path,(raw b.call).content⟩ a⟩
      (stockWrites x raw trim host) := by
  cases entered : body x with
  | none => simp [stockWrites,entered,Holds]
  | some b =>
    by_cases skip : (b.call.name != "write" || decide (b.site ≠ .fs)) = true
    · simp only [stockWrites,entered,skip,ite_true,Id.run,pure]
      simp [Holds]
    · obtain ⟨name,site⟩ : b.call.name = "write" ∧ b.site = .fs := by simpa using Bool.eq_false_iff.mpr skip
      have auth := body_authorized x b entered
      obtain ⟨_,_,gate,stages,n,v,_,row,id,key,_⟩ := body_authorized x b entered
      rw [site] at row
      obtain ⟨mounted,reached,binding,change,on,_,factory⟩ := fs_factory _ _ _ row
      have vn := key.trans name
      rw [vn] at factory on
      have orig : stockOrigin x b := ⟨mounted,reached,binding,change,on,n,by simpa only [factory] using row,by simpa only [factory,WebFsSurface.install] using id⟩
      simp only [stockWrites,entered,skip,Id.run,pure]
      refine ⟨?_,fun _ _ refuse => refuse ⟨gate,stages⟩,?_⟩
      · intro ev hit
        rcases List.mem_cons.mp hit with rfl | mapped
        · exact ⟨auth,name,orig⟩
        · obtain ⟨_,_,rfl⟩ := List.mem_map.mp mapped
          exact ⟨auth,name,orig⟩
      · intro entry op hit
        rcases List.mem_cons.mp hit with impossible | mapped
        · contradiction
        · obtain ⟨a,issued,eq⟩ := List.mem_map.mp mapped
          cases eq
          obtain ⟨args,parsed,hit⟩ := List.mem_flatMap.mp issued
          have decoded : WriteInputSource.parse trim (raw b.call) = some args := by simpa using parsed
          by_cases blank : trim (raw b.call).file_path = ""
          · simp [WriteInputSource.parse,blank] at decoded
          · simp [WriteInputSource.parse,blank] at decoded
            subst args
            exact ⟨blank,Dsh.publish_scope _ _ _ hit⟩

/-- Default local policy before a session override or a confirmed escalation.
    The same actor and call ID used for the batch slot identify the sandbox ask. -/
structure SessionPolicy where
  workspace : String
  extra : Option (List String)
  sessionId : Option String
  log : List Escalation.Event
  decision : Escalation.Decision

def SessionPolicy.base (p : SessionPolicy) : Escalation.Policy :=
  ⟨PtyPolicySource.baseMode,p.workspace,p.extra,p.sessionId⟩

def sandboxCall (x : Slot) (b : Body) : Escalation.Call :=
  ⟨some x.registry.actor,b.call.name,b.call.id⟩

def sandboxArgs (raw : WriteInputSource.Fields) (trim : String → String) : Escalation.Args :=
  ⟨raw.sandbox_permissions,raw.justification,(trim (raw.justification.getD "")).isEmpty⟩

def effective (x : Slot) (b : Body) (raw : WriteInputSource.Fields) (trim : String → String)
    (p : SessionPolicy) :=
  Escalation.fromHistory .file p.base (sandboxCall x b) (sandboxArgs raw trim) p.decision p.log

def withPolicy (x : Slot) (raw : ExecutorEntry.Call → WriteInputSource.Fields) (trim : String → String)
    (p : Body → SessionPolicy) (host : Body → Run) (b : Body) : Run :=
  {host b with policy := (effective x b (raw b.call) trim (p b)).output}

/-- Both failed and successful publication attempts carry the policy from
    this invocation. A wider-than-standing mode needs its own matching
    sandbox approval even on the direct-allow tool path. -/
theorem default_handoff (x : Slot) (raw : ExecutorEntry.Call → WriteInputSource.Fields)
    (trim : String → String) (p : Body → SessionPolicy) (host : Body → Run) (b : Body) (a : Attempt)
    (hit : Event.handoff b a ∈ stockWrites x raw trim (withPolicy x raw trim p host)) :
    let input := raw b.call
    let session := p b
    let caller := sandboxCall x b
    let saved := Escalation.savedFor caller session.log
    admitted x b ∧ stockOrigin x b ∧ a.content = input.content ∧
    ∃ out, (effective x b input trim session).output = some out ∧
      (out.mode ≠ saved.mode.getD session.base.mode →
        ∃ why, input.sandbox_permissions = some out.mode ∧ input.justification = some why ∧
          Escalation.admitted caller {session.decision with policy := saved.policy.getD session.decision.policy} ∧
          (effective x b input trim session).asked = some (Escalation.question caller out.mode why)) ∧
      ((out.mode = "danger-full-access" ∧ ∃ initial, (host b).resolveInput input.file_path = some initial ∧
          a.path = initial.key) ∨
       (out.mode = "workspace-write" ∧ ∃ initial actual root,
          (host b).resolveInput input.file_path = some initial ∧
          (host b).host.resolve initial.display = some actual ∧ a.path = actual.key ∧
          listedRoot (host b).host out root ∧ (host b).host.under a.path root = some true)) := by
  intro input session caller saved
  have result := write_verdict x raw trim (withPolicy x raw trim p host)
  obtain ⟨auth,_,installed⟩ := result.1 _ hit
  obtain ⟨_,bytes,initial,out,path,sent,mode⟩ := result.2.2 _ _ hit
  refine ⟨auth,installed,bytes,out,sent,?_,?_⟩
  · intro changed
    obtain ⟨why,desired,just,_,_,ok,asked,_⟩ :=
      Escalation.changed_requires_approval .file
        {session.base with mode := saved.mode.getD session.base.mode} caller
        (sandboxArgs input trim) {session.decision with policy := saved.policy.getD session.decision.policy}
        out sent changed
    exact ⟨why,desired,just,ok,asked⟩
  · rcases mode with ⟨full,key⟩ | ⟨ws,target,root,resolve,key,listed,beneath⟩
    · exact Or.inl ⟨full,initial,path,key⟩
    · exact Or.inr ⟨ws,initial,target,root,path,resolve,key,listed,beneath⟩

private theorem policy_fields (base out : Escalation.Policy) (caller : Escalation.Call)
    (args : Escalation.Args) (decision : Escalation.Decision)
    (send : (Escalation.apply .file base caller args decision).output = some out) :
    out.workspaceRoot = base.workspaceRoot ∧ out.extra = base.extra ∧ out.sessionId = base.sessionId := by
  unfold Escalation.apply at send
  split at send
  · cases send; exact ⟨rfl,rfl,rfl⟩
  · contradiction
  · unfold Escalation.decide at send
    split at send
    · cases send; exact ⟨rfl,rfl,rfl⟩
    · split at send
      · dsimp only at send
        split at send
        · cases send; exact ⟨rfl,rfl,rfl⟩
        · contradiction
      · contradiction

/-- Use the same Session object for the workspace service, registered roots,
    public session ID and the event log. A failed resolution supplies no
    backend policy. Caller identity is still the Agent, not the Session ID. -/
def sessionRun (x : Slot) (services : PtyProvider.SessionPolicy) (sessionOf : Nat → Nat)
    (logs : Nat → List Escalation.Event) (decision : Body → Escalation.Decision)
    (raw : ExecutorEntry.Call → WriteInputSource.Fields) (trim : String → String) (host : Body → Run)
    (b : Body) : Run :=
  let sid := sessionOf x.registry.actor
  let output := (PtyProvider.resolve services sid).bind fun snapshot =>
    let p : SessionPolicy := ⟨snapshot.workspaceRoot,snapshot.extra,snapshot.sessionId,logs sid,decision b⟩
    (effective x b (raw b.call) trim p).output
  {host b with policy := output}

/-- Confining provider with default startup mode. Workspace membership now
    refers to this session's effective directory and registered roots, even
    when an approved mode change intervenes. -/
theorem session_handoff (x : Slot) (services : PtyProvider.SessionPolicy) (sessionOf : Nat → Nat)
    (logs : Nat → List Escalation.Event) (decision : Body → Escalation.Decision)
    (raw : ExecutorEntry.Call → WriteInputSource.Fields) (trim : String → String)
    (host : Body → Run) (b : Body) (a : Attempt)
    (hit : Event.handoff b a ∈ stockWrites x raw trim (sessionRun x services sessionOf logs decision raw trim host)) :
    let sid := sessionOf x.registry.actor
    let run := sessionRun x services sessionOf logs decision raw trim host b
    admitted x b ∧ stockOrigin x b ∧ Dsh.resourceScope run ⟨(raw b.call).file_path,(raw b.call).content⟩ a ∧
    ∃ out, run.policy = some out ∧
      (logs sid = [] → (raw b.call).sandbox_permissions = none → (raw b.call).justification = none →
        out.mode = "workspace-write") ∧ out.sessionId = some (services.publicId sid) ∧
      out.workspaceRoot = (services.cwd sid).getD ((services.header sid).getD services.defaultRoot) ∧
      ∀ dir ∈ out.extra.getD [], dir ∈ services.configured.getD [] ∨ dir ∈ (services.registrations sid).getD [] := by
  intro sid run
  have verdict := write_verdict x raw trim (sessionRun x services sessionOf logs decision raw trim host)
  obtain ⟨auth,_,installed⟩ := verdict.1 _ hit
  obtain ⟨_,scope⟩ := verdict.2.2 _ _ hit
  obtain ⟨_,_,out,_,policy,_⟩ := scope
  have issued : run.policy = some out := policy
  obtain ⟨snapshot,resolved,sent⟩ := Option.bind_eq_some_iff.mp issued
  obtain ⟨_,session,workspace,extra⟩ := PtyProvider.policy_origin services sid snapshot resolved
  let p : SessionPolicy := ⟨snapshot.workspaceRoot,snapshot.extra,snapshot.sessionId,logs sid,decision b⟩
  let caller := sandboxCall x b
  let saved := Escalation.savedFor caller p.log
  obtain ⟨sameRoot,sameExtra,sameId⟩ := policy_fields {p.base with mode := saved.mode.getD p.base.mode}
    out caller (sandboxArgs (raw b.call) trim) {p.decision with policy := saved.policy.getD p.decision.policy} sent
  have ordinary (empty : logs sid = []) (mode : (raw b.call).sandbox_permissions = none)
      (why : (raw b.call).justification = none) : out.mode = "workspace-write" := by
    have produced : (effective x b (raw b.call) trim p).output = some out := sent
    have unchanged : p.base = out := by
      simpa [effective,Escalation.fromHistory,Escalation.savedFor,Escalation.apply,Escalation.route,
        sandboxCall,sandboxArgs,p,empty,mode,why] using produced
    exact congrArg Escalation.Policy.mode unchanged.symm
  exact ⟨auth,installed,(verdict.2.2 _ _ hit).2,out,issued,ordinary,sameId.trans session,sameRoot.trans workspace,
    fun dir member => extra dir (sameExtra ▸ member)⟩

end HarnessSecurity.P1WriteDispatch
