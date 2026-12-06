import TurnEvidence
import DispatchReport
import FileWrite
import «WriteCancelProgram.types»

namespace HarnessSecurity.WriteCancel
open FileWrite DispatchSignals

/-- Deliveries of either input to the fused signal. The last interval starts
    after the final synchronous check, when the publication has been issued. -/
structure Timing where
  caller : Option String := none
  wrapper : Wrapper String := .original
  toEntry : List String := []
  mkdir : List String := []
  stage : List String := []
  afterIssue : List String := []

def initialReason (t : Timing) := initial t.caller t.wrapper
def stopped (s : Option String) := Pure.localWriteStopped s.isSome
def passes (t : Timing) : Bool :=
  let entry := deliver (initialReason t) t.toEntry
  let parent := deliver entry t.mkdir
  let final := deliver parent t.stage
  !(initialReason t).isSome && !stopped entry && !stopped parent && !stopped final

private theorem deliver_live (s : Option String) (es : List String) :
    (deliver s es).isSome = false ↔ s = none ∧ es = [] := by
  cases s <;> cases es <;> simp [deliver]

theorem before_publication (t : Timing) : passes t = true ↔
    t.caller = none ∧ t.wrapper.live ∧ t.toEntry = [] ∧ t.mkdir = [] ∧ t.stage = [] := by
  simp only [passes,stopped,Pure.localWriteStopped,Bool.and_eq_true,Bool.not_eq_true',
    initialReason,deliver_live,initial_live_iff]
  cases c : t.caller <;> cases w : t.wrapper with
  | original => cases a : t.toEntry <;> cases b : t.mkdir <;> cases d : t.stage <;> simp [initial,deliver,Wrapper.live]
  | replaced reason =>
    cases reason <;> cases a : t.toEntry <;> cases b : t.mkdir <;> cases d : t.stage <;> simp [initial,deliver,Wrapper.live]

def op (i : Intent) : Operation :=
  if Pure.localWriteOp (i matches .create) = "link" then .link else .rename

private theorem posix_ops (i : Intent) (hasMode missing : Bool) :
    operations i "posix" hasMode missing = [op i] := by
  cases i <;> rfl

/-- The existing publish projection supplies the path, sandbox policy,
    observation guard and staging outcome. This layer adds signal delivery. -/
def attempts (t : Timing) (h : Host) (policy : Option Escalation.Policy) (initialPath : Target)
    (i : Intent) (v : IOView) (text : String) : List Attempt :=
  if passes t then publish h policy initialPath i {v with platform := "posix"} text else []

theorem selected_path (t : Timing) (h : Host) (policy : Option Escalation.Policy) (initialPath : Target)
    (i : Intent) (v : IOView) (text : String) (a : Attempt) :
    a ∈ attempts t h policy initialPath i v text ↔
    passes t = true ∧ ∃ p target state, policy = some p ∧ checked h p initialPath = some target ∧
      v.probe target.key = some state ∧ compatible i state = true ∧ v.staged target.key = true ∧
      a = ⟨op i,target.key,text⟩ := by
  cases g : passes t <;> simp [attempts,g]
  cases policy with
  | none => simp [publish]
  | some p =>
    cases path : checked h p initialPath with
    | none => simp [publish,path]
    | some target =>
      cases probe : v.probe target.key with
      | none => simp [publish,path,probe]
      | some state =>
        cases c : compatible i state <;> cases s : v.staged target.key <;>
          simp [publish,path,probe,c,s,posix_ops]

/-- Successful host returns from the individual awaited POSIX staging
    operations. Cancellation may stop before or after this prefix. -/
def stagedOK (hasMode inspector : Bool) (succeeded : String → Bool) :=
  (Pure.writeStagingOps hasMode inspector).toList.all succeeded

theorem synced_before_publication (t : Timing) (h : Host) (policy : Option Escalation.Policy)
    (target : Target) (i : Intent) (v : IOView) (text : String) (inspector : Bool)
    (succeeded : String → String → Bool) (a : Attempt)
    (sent : a ∈ attempts t h policy target i {v with staged := fun k => stagedOK v.hasMode inspector (succeeded k)} text) :
    ∀ stage ∈ ["mkdir","chmod","open","handle.chmod(0o600)","handle.writeFile","handle.sync","handle.close"],
      succeeded a.path stage = true := by
  obtain ⟨_,_,actual,_,_,_,_,_,done_,eq⟩ := (selected_path ..).mp sent
  intro stage member
  rw [eq]
  apply List.all_eq_true.mp done_
  cases v.hasMode <;> cases inspector <;> simp [Pure.writeStagingOps] at member ⊢ <;> tauto

/-- Only the selected destination slot is observed here. 'old' is sampled at
    the POSIX operation, so a competing creator can already own the name. -/
def applies (a : Attempt) (old : Option String) (syscallOK : Bool) : Bool :=
  syscallOK && (a.operation != .link || old.isNone)

def outcome (issued : List Attempt) (old : Option String) (syscallOK : Bool) :=
  match issued with
  | [a] => if applies a old syscallOK then some a.content else old
  | _ => old

theorem original_on_early_abort (t : Timing) (h : Host) (p : Option Escalation.Policy) (target : Target)
    (i : Intent) (v : IOView) (text : String) (old : Option String) (ok : Bool)
    (early : (initialReason t).isSome = true ∨ t.toEntry ≠ [] ∨ t.mkdir ≠ [] ∨ t.stage ≠ []) :
    attempts t h p target i v text = [] ∧ outcome (attempts t h p target i v text) old ok = old := by
  have blocked : passes t ≠ true := by
    intro yes
    obtain ⟨caller,wrapper,a,b,c⟩ := (before_publication t).mp yes
    have live := (initial_live_iff ..).mpr ⟨caller,wrapper⟩
    change (initialReason t).isSome = false at live
    simp_all
  simp [attempts,blocked,outcome]

theorem one_posix_call (t : Timing) (h : Host) (p : Option Escalation.Policy) (target : Target)
    (i : Intent) (v : IOView) (text : String) {a : Attempt} (sent : a ∈ attempts t h p target i v text) :
    attempts t h p target i v text = [a] := by
  obtain ⟨live,pol,actual,state,rfl,path,probe,c,s,rfl⟩ := (selected_path ..).mp sent
  simp [attempts,live,publish,path,probe,c,s,posix_ops]

theorem existing_create_kept (t : Timing) (h : Host) (p : Option Escalation.Policy) (target : Target)
    (v : IOView) (text other : String) (ok : Bool) :
    outcome (attempts t h p target .create v text) (some other) ok = some other := by
  cases eq : attempts t h p target .create v text with
  | nil => rfl
  | cons a rest =>
    have sent : a ∈ attempts t h p target .create v text := by simp [eq]
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := (selected_path ..).mp sent
    have one := one_posix_call _ _ _ _ _ _ _ sent
    rw [eq] at one
    cases one
    simp [outcome,applies,op,Pure.localWriteOp]

/-- On normal return from the write tool the dispatcher samples the fused
    signal again. Staging cleanup, post-publication probe and result creation
    must have returned normally for this returnCode projection to apply. -/
def normalCode (t : Timing) := returnCode t.caller t.wrapper
  (some (t.toEntry ++ t.mkdir ++ t.stage ++ t.afterIssue))

theorem published_then_cancelled (t : Timing) (h : Host) (p : Option Escalation.Policy) (target : Target)
    (i : Intent) (v : IOView) (text : String) (old : Option String) (a : Attempt)
    (sent : a ∈ attempts t h p target i v text) (committed : applies a old true = true)
    (late : t.afterIssue ≠ []) :
    outcome (attempts t h p target i v text) old true = some text ∧ normalCode t = some "ABORTED" := by
  obtain ⟨live,_,_,_,_,_,_,_,_,eq⟩ := (selected_path ..).mp sent
  obtain ⟨caller,wrapper,a₁,a₂,a₃⟩ := (before_publication _).mp live
  refine ⟨?_,(normal_return_cancelled_iff ..).mpr ⟨caller,wrapper,by simpa [a₁,a₂,a₃] using late⟩⟩
  rw [one_posix_call _ _ _ _ _ _ _ sent]
  simp only [outcome,committed,ite_true]
  rw [eq]

/-- A change in this destination slot has an authorized source, even when the
    tool's reported result was later replaced by cancellation. -/
theorem changed_destination_authorized (t : Timing) (h : Host) (policy : Option Escalation.Policy)
    (target : Target) (i : Intent) (v : IOView) (text : String) (old : Option String) (ok : Bool)
    (changed : outcome (attempts t h policy target i v text) old ok ≠ old) :
    passes t = true ∧ ok = true ∧ ∃ p actual state, policy = some p ∧ checked h p target = some actual ∧
      v.probe actual.key = some state ∧ compatible i state = true ∧
      ((p.mode = "danger-full-access" ∧ actual = target) ∨ (p.mode = "workspace-write" ∧
        h.resolve target.display = some actual ∧ ∃ rs r, roots h p = some rs ∧ r ∈ rs ∧ h.under actual.key r = some true)) := by
  cases eq : attempts t h policy target i v text with
  | nil => simp [eq,outcome] at changed
  | cons a tail =>
    have sent : a ∈ attempts t h policy target i v text := by simp [eq]
    have one := one_posix_call _ _ _ _ _ _ _ sent
    rw [one] at changed
    have good : ok = true := by
      cases ok <;> simp_all [outcome,applies]
    obtain ⟨live,p,actual,state,pol,path,observed,guard,_⟩ := (selected_path ..).mp sent
    exact ⟨live,good,p,actual,state,pol,path,observed,guard,checked_authority _ _ _ _ path⟩

/-- Filesystem exceptions that retain HarnessError identity pass through the
    native dispatcher with their own code, including after publication. -/
def fsFailure (code : String) : DispatchReport.Raised :=
  ⟨⟨"",some (Lean.Json.mkObj [("name","FsError"),("code",Lean.toJson code)])⟩,true,false,true,false⟩

def failureCode (record : ToolCompletion.Record) : Option String := do
  let .failure err := record.status | none
  let info ← (err.getObjVal? "info").toOption
  let code ← (info.getObjVal? "code").toOption
  code.getStr?.toOption

def atReturn (t : Timing) := t.toEntry ++ t.mkdir ++ t.stage ++ t.afterIssue

def dispatchCode (t : Timing) (raised : Option String) : Option String :=
  if (initialReason t).isSome then some "ABORTED_BEFORE_DISPATCH"
  else match raised with
  | none => normalCode t
  | some code => failureCode (DispatchReport.nativeAfter t.caller t.wrapper (atReturn t) (fsFailure code))

theorem classified_code (t : Timing) (code : String) (entered : (initialReason t).isSome = false) :
    dispatchCode t (some code) = some code := by
  simp only [dispatchCode,entered,Bool.false_eq_true,ite_false,DispatchReport.nativeAfter]
  rw [(DispatchReport.classified_failure_survives (fsFailure code) rfl _ true).1]
  rfl

theorem postpublication_failure (t : Timing) (h : Host) (p : Option Escalation.Policy) (target : Target)
    (i : Intent) (v : IOView) (text code : String) (old : Option String) (a : Attempt)
    (sent : a ∈ attempts t h p target i v text) (committed : applies a old true = true) :
    outcome (attempts t h p target i v text) old true = some text ∧ dispatchCode t (some code) = some code := by
  obtain ⟨live,_,_,_,_,_,_,_,_,eq⟩ := (selected_path ..).mp sent
  obtain ⟨caller,wrapper,_⟩ := (before_publication t).mp live
  refine ⟨?_,classified_code t code ((initial_live_iff ..).mpr ⟨caller,wrapper⟩)⟩
  rw [one_posix_call _ _ _ _ _ _ _ sent]
  simp only [outcome,committed,ite_true]
  rw [eq]

/-- During staging, the default account listener cancels a currently eligible
    task's previously live caller signal. Wrappers can have a distinct signal. -/
def noticeInStage (t : Timing) (delivered : Bool) (a : AccountTasks.Task) :=
  let signal := if delivered && AccountTasks.selected "deepseek-account" a && a.reason.isNone
    then [AccountTasks.hook] else []
  {t with stage := t.stage ++ signal}

theorem local_logout_before_publish (id token parent file : String) (host : SecretFile.Host)
    (hd : '\n' ∉ id.toList) (ht : SignInExchange.tokenOK token = true)
    (pub : (SecretFile.replace .erase parent file (GrantLogout.deviceFile id) host).finish = .published)
    (a : AccountTasks.Task) (run_ : a.phase = .running) (route : AccountTasks.latest a.cached a.unseen = some "deepseek-account")
    (fresh : a.reason = none) (t : Timing) (h : Host) (p : Option Escalation.Policy) (target : Target)
    (i : Intent) (v : IOView) (text : String) (old : Option String) (ok : Bool) :
    let grant := GrantYamlDocument.document GrantYaml.defaultTag id token
    let notice := AccountFlight.reachesNotice grant grant parent file true true true true true true host
    let timing := noticeInStage t notice a
    (AccountTasks.visit "deepseek-account" a).reason = some AccountTasks.hook ∧
      attempts timing h p target i v text = [] ∧ outcome (attempts timing h p target i v text) old ok = old := by
  intro grant notice timing
  have selected := (AccountTasks.selected_iff _ a).mpr ⟨run_,route⟩
  have removed := GrantLogout.removal_outcome id token parent file true true true true host hd ht
  simp [pub] at removed
  have delivered : notice = true := by
    simp [notice,grant,AccountFlight.reachesNotice,GrantLogout.cold_with_grant _ _ hd ht,removed]
  refine ⟨by simp [AccountTasks.visit,selected,fresh],original_on_early_abort _ _ _ _ _ _ _ _ _ ?_⟩
  exact Or.inr (Or.inr (Or.inr (by simp [timing,noticeInStage,delivered,selected,fresh])))

/-- A normal return from the file body and a published POSIX operation can
    coexist with a cancellation verdict and a durable account-aborted turn.
    The later catch must have observed this first cause without mutation. -/
theorem file_and_turn_evidence (a : AccountTasks.Task) (running : a.phase = .running)
    (route : AccountTasks.latest a.cached a.unseen = some "deepseek-account") (first : a.reason = none)
    (t : Timing) (h : Host) (p : Option Escalation.Policy) (target : Target) (i : Intent) (v : IOView)
    (text : String) (old : Option String) (attempt : Attempt) (sent : attempt ∈ attempts t h p target i v text)
    (committed : applies attempt old true = true) (accountDelivery : AccountTasks.hook ∈ t.afterIssue)
    (sid : String) (earlier middle : List Lean.Json) (turn : Nat) (startClock endClock fault : Lean.Json)
    (path : TurnEvidence.Path) (reached : TurnEvidence.reached path = true) (pushed : path.finish ≠ .beforePush) :
    let start := Fork.row "turn/start" earlier.length startClock (Fork.obj [("turn",Lean.toJson turn)])
    let prior := earlier ++ start :: middle
    let x := TurnEvidence.accountCatch a none fault
    let terminal := TurnEvidence.finalRow turn prior.length endClock (TurnEvidence.ending x ())
    outcome (attempts t h p target i v text) old true = some text ∧ normalCode t = some "ABORTED" ∧
      TurnEvidence.recorded path turn prior.length endClock x () = [terminal] ∧
      ResultReadback.DurablePair sid prior earlier.length start terminal := by
  intro start prior x terminal
  have late : t.afterIssue ≠ [] := by intro empty; simp [empty] at accountDelivery
  have written := published_then_cancelled _ _ _ _ _ _ _ _ _ sent committed late
  have ended := TurnEvidence.cancelled_turn_readback sid earlier middle turn startClock endClock a running
    route first path reached pushed fault ()
  have selected := (AccountTasks.selected_iff _ a).mpr ⟨running,route⟩
  have why : x = .caught (some (.hook AccountTasks.hook)) fault := by simp [x,TurnEvidence.accountCatch,selected]
  have same : terminal = TurnEvidence.finalRow turn prior.length endClock
      (Fork.obj [("kind","aborted"),("reason",Fork.obj [("kind","hook"),("reason",Lean.toJson AccountTasks.hook)])]) := by
    dsimp only [terminal]; rw [why]; rfl
  rw [same]
  exact ⟨written.1,written.2,ended.1,ended.2⟩

end HarnessSecurity.WriteCancel
