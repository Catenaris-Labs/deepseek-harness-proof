import Delegation
import PolicyCache
import «ChildStartProgram.types»

namespace HarnessSecurity.ChildStart
open Pure PolicyCache

/-- Capture samples the explicit parent override on this Session before directory
    resolution. The later child seed may already contain different permissions. -/
def captureAt (name : Option String) (sandbox approval : Bool) (parentPre parentTail : List E) :=
  Delegation.capture name (if sandbox then selected mode parentPre parentTail else none) approval

def seedRows (c : Delegation.Captured) : List E :=
  c.sandbox.toList.map (fun m => ⟨dsRow0,m,""⟩) ++
  c.approval.toList.map (fun p => ⟨dsRow1,"",p⟩) ++
  c.identity.toList.map (fun _ => ⟨dsRow2,"",""⟩)

def setupRows (fresh : Bool) (c : Delegation.Captured) : List E := if fresh then seedRows c else []

def beforeSeed (named fresh : Bool) := ["sessionAnnounced"] ++ (dsPre named fresh).toList
def setup (named fresh structured : Bool) (c : Delegation.Captured) :=
  beforeSeed named fresh ++ (setupRows fresh c).map Escalation.Event.tag ++ (dsPost named fresh structured).toList

/-- The factory can publish only after setup wins the cancellation race and
    every intervening liveness check returns. If cancellation wins, the
    asynchronous setup may still finish; it has no continuation into enter. -/
def publication (won live : Bool) : List String :=
  (dsPublish won live).toList

def path (named fresh structured : Bool) (c : Delegation.Captured) :=
  setup named fresh structured c ++ publication true true

/-- Observable calls that returned normally before failure/cancellation or the
    end of this startup. Throwing callbacks can have effects of their own. -/
def returned (named fresh structured : Bool) (c : Delegation.Captured) (n : Nat) :=
  (path named fresh structured c).take n

theorem resume_has_no_delegated_rows (c : Delegation.Captured) : setupRows false c = [] := rfl

theorem seed_folds (c : Delegation.Captured) (m p : Option String) :
    (seedRows c).foldl mode m = c.sandbox.or m ∧ (seedRows c).foldl policy p = c.approval.or p := by
  rcases c with ⟨name,sandbox,approval⟩
  cases name <;> cases sandbox <;> cases approval <;> exact ⟨rfl,rfl⟩

private theorem no_enter (named fresh structured : Bool) (c : Delegation.Captured) :
    "agentEnter" ∉ setup named fresh structured c := by
  rcases c with ⟨name,m,p⟩
  cases named <;> cases fresh <;> cases structured <;> cases name <;> cases m <;> cases p <;> exact of_decide_eq_true rfl

theorem entry_iff (named fresh structured : Bool) (c : Delegation.Captured) (n : Nat) :
    "agentEnter" ∈ returned named fresh structured c n ↔ (setup named fresh structured c).length < n := by
  let prior := setup named fresh structured c
  change "agentEnter" ∈ (prior ++ ["agentEnter","agentAnnounce","resident","subagentStart"]).take n ↔ prior.length < n
  by_cases h : n ≤ prior.length
  · rw [List.take_append_of_le_length h]
    have absent : "agentEnter" ∉ prior.take n := fun hx => no_enter named fresh structured c (List.mem_of_mem_take hx)
    simp [absent]; omega
  · rw [List.take_append]
    have diff : 0 < n-prior.length := by omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt diff)
    simp [hk]; omega

theorem registered_after_all_setup (named fresh structured : Bool) (c : Delegation.Captured) (n : Nat)
    (registered : "agentEnter" ∈ returned named fresh structured c n) :
    (returned named fresh structured c n).take (setup named fresh structured c).length =
      setup named fresh structured c := by
  have lt := (entry_iff ..).mp registered
  simp [returned,path,List.take_take,Nat.min_eq_left (Nat.le_of_lt lt)]

/-- If a policy append fails, all earlier successful appends form the corresponding
    prefix. No subsequent setup boundary could have returned through this factory. -/
theorem interrupted_seed (named structured : Bool) (c : Delegation.Captured) (k : Nat)
    (inside : k < (seedRows c).length) :
    let n := (beforeSeed named true).length + k
    returned named true structured c n = beforeSeed named true ++ ((seedRows c).take k).map Escalation.Event.tag ∧
    "agentEnter" ∉ returned named true structured c n := by
  dsimp only
  constructor
  · simp [returned,path,setup,setupRows,List.append_assoc,List.take_append, Nat.le_of_lt inside]
  · rw [entry_iff]
    simp [setup,setupRows]; omega

theorem captured_history (name : Option String) (hasApproval : Bool) (pre tail : List E) :
    (captureAt name true hasApproval pre tail).sandbox = (pre++tail).foldl mode none := by
  simp [captureAt,Delegation.capture,selected_replay]

private theorem unchanged (step : σ → E → σ) (s : σ) (xs : List E)
    (skip : ∀ e ∈ xs, ∀ old, step old e = old) : xs.foldl step s = s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,skip x (by simp),ih s (by intro e he; exact skip e (List.mem_cons_of_mem x he))]

/-- prepareContinuable is invoked after the directory await. The sequence in
    this second parent snapshot is the row's actual sequence, not its call ID. -/
def providerCut (forked : Bool) (history : List E) : Nat :=
  if forked then
    (((numbered 0 history).reverse.find? (fun r => dsCompleted r.2.tag)).map (fun r => r.1 + 1)).getD 0
  else 0

def providerSeed (forked : Bool) (history : List E) := history.take (providerCut forked history)

private theorem mode_source (xs : List E) (s : Option String) (m : String)
    (lastMode : xs.foldl mode s = some m) :
    s = some m ∨ ∃ e ∈ xs, escalationModeEvent e.tag = true ∧ e.mode = m := by
  induction xs generalizing s with
  | nil => exact .inl lastMode
  | cons x xs ih =>
    obtain start | ⟨e,mem,tag,value⟩ := ih (mode s x) lastMode
    · cases h : escalationModeEvent x.tag with
      | false => exact .inl (by simpa [mode,h] using start)
      | true => exact .inr ⟨x,by simp,h,by simpa [mode,h] using start⟩
    · exact .inr ⟨e,List.mem_cons_of_mem _ mem,tag,value⟩

private theorem no_mode_when_unset (xs : List E) (s : Option String) (unset : xs.foldl mode s = none) :
    s = none ∧ ∀ e ∈ xs, escalationModeEvent e.tag = false := by
  induction xs generalizing s with
  | nil => exact ⟨unset,by simp⟩
  | cons x xs ih =>
    obtain ⟨before,rest⟩ := ih (mode s x) unset
    cases tag : escalationModeEvent x.tag with
    | true => simp [mode,tag] at before
    | false => exact ⟨by simpa [mode,tag] using before,by
                         intro y hy; rcases List.mem_cons.mp hy with rfl | ht
                         · exact tag
                         · exact rest y ht⟩

theorem spawn_has_no_seed (history : List E) : providerSeed false history = [] := rfl

/-- The parent may acquire its first explicit mode between capture and
    provider preparation. With no new mode in the child's local setup, an
    explicit uncaptured value must come from a post-capture parent row
    included in the fork seed, not from the uncompleted end of its log. -/
theorem uncaptured_mode_origin (forked : Bool) (earlier between localRows : List E) (m : String)
    (unset : earlier.foldl mode none = none)
    (localQuiet : ∀ e ∈ localRows, escalationModeEvent e.tag = false)
    (observed : (providerSeed forked (earlier++between) ++ localRows).foldl mode none = some m) :
    forked = true ∧ ∃ e ∈ between, e ∈ providerSeed forked (earlier++between) ∧
      escalationModeEvent e.tag = true ∧ e.mode = m := by
  have skip (v : Option String) := unchanged mode v localRows (by intro e mem old; simp [mode,localQuiet e mem])
  rw [List.foldl_append,skip] at observed
  obtain impossible | ⟨e,member,tag,value⟩ := mode_source _ _ _ observed
  · contradiction
  · have h := List.mem_of_mem_take (by exact member : e ∈ (earlier++between).take (providerCut forked (earlier++between)))
    have later : e ∈ between := by
      rcases List.mem_append.mp h with old | recent
      · have absent := (no_mode_when_unset earlier none unset).2 e old
        simp_all
      · exact recent
    refine ⟨?_,e,later,member,tag,value⟩
    cases forked <;> simp_all [spawn_has_no_seed]

theorem seed_ends_at_completed_turn (prior future : List E) (e : E) (done_ : dsCompleted e.tag = true)
    (pending : ∀ x ∈ future, dsCompleted x.tag = false) :
    providerSeed true (prior++e::future) = prior++[e] := by
  have miss (n : Nat) : ((numbered n future).reverse.find? (fun r => dsCompleted r.2.tag)) = none := by
    induction future generalizing n with
    | nil => rfl
    | cons x xs ih =>
      have quiet : ∀ y ∈ xs, dsCompleted y.tag = false := fun y hy => pending y (List.mem_cons_of_mem _ hy)
      simp [numbered,List.find?_append,ih quiet (n+1),pending x (by simp)]
  simp [providerSeed,providerCut,numbered_append,numbered,List.find?_append,miss,done_,List.take_append]


/-- Each generation may have its own fork seed and append unrelated rows before
    the next delegation. Parent permission is sampled independently at each hop. -/
structure Hop where
  name : Option String
  beforeSetup : List E
  afterSetup : List E

def nextLog (parent : List E) (child : Hop) :=
  child.beforeSetup ++ seedRows (captureAt child.name true true [] parent) ++ child.afterSetup

def descendant (parent : List E) (chain : List Hop) := chain.foldl nextLog parent

theorem child_mode_at_next_capture (parent : List E) (child : Hop)
    (stable : ∀ e ∈ child.afterSetup, escalationModeEvent e.tag = false) :
    (nextLog parent child).foldl mode none =
      (parent.foldl mode none).or (child.beforeSetup.foldl mode none) := by
  have eq := (seed_folds (captureAt child.name true true [] parent) (child.beforeSetup.foldl mode none) none).1
  have later (s : Option String) := unchanged mode s child.afterSetup (by intro e he old; simp [mode,stable e he])
  simp only [nextLog,List.foldl_append,later,eq,captured_history,List.nil_append]

theorem descendant_retains_explicit_mode (parent : List E) (chain : List Hop) (m : String)
    (standing : parent.foldl mode none = some m)
    (stable : ∀ child ∈ chain, ∀ e ∈ child.afterSetup, escalationModeEvent e.tag = false) :
    (descendant parent chain).foldl mode none = some m := by
  induction chain generalizing parent with
  | nil => exact standing
  | cons child tail ih =>
    apply ih (nextLog parent child)
    · rw [child_mode_at_next_capture _ _ (stable child (by simp)),standing]; rfl
    · intro x hx; exact stable x (List.mem_cons_of_mem child hx)


/-- Even if tool mode and approval are sampled at different log cuts, a
    child still carrying its delegated 'never' pin cannot hand a wider policy
    to the adapter. Only the parent's explicitly captured override can replace
    the mode already present in the child's own seed. -/
theorem child_tool_bound (name : Option String) (parentA parentB childLog mt atail : List E)
    (f : Escalation.Family) (p : Escalation.Policy) (c : Escalation.Call) (a : Escalation.Args)
    (d : Escalation.Decision) (out : Escalation.Policy)
    (agent : c.agent.isSome = true) (noMode : ∀ e ∈ mt, escalationModeEvent e.tag = false)
    (noPolicy : ∀ e ∈ atail, escalationPolicyEvent e.tag = false) :
    let inherited := captureAt name true true parentA parentB
    let base := childLog ++ seedRows inherited
    (tool f p c a d base mt base atail).output = some out →
      out.mode = (((parentA++parentB).foldl mode none).or (childLog.foldl mode none)).getD p.mode := by
  dsimp only
  let cap := captureAt name true true parentA parentB
  have m := (seed_folds cap (childLog.foldl mode none) (childLog.foldl policy none)).1
  have q := (seed_folds cap (childLog.foldl mode none) (childLog.foldl policy none)).2
  have pin : cap.approval = some "never" := rfl
  have keepM (v : Option String) := unchanged mode v mt (by intro e mem old; simp [mode,noMode e mem])
  have keepP (v : Option String) := unchanged policy v atail (by intro e mem old; simp [policy,noPolicy e mem])
  intro sent
  have result := independent_cuts f p c a d (childLog++seedRows cap) mt (childLog++seedRows cap) atail out agent sent
  simp only [List.foldl_append,keepM,keepP,m,q,pin,Option.some_or,Option.getD_some] at result
  rcases result with eq | ⟨_,_,_,_,_,grant,_⟩
  · exact eq.trans (by rw [show cap.sandbox = _ from captured_history name true parentA parentB])
  · exact False.elim (grant.2.2.2.1 rfl)

theorem cancellation_stops_registration (live : Bool) : publication false live = [] := rfl

theorem registration_requires_live_setup (won live : Bool) :
    "agentEnter" ∈ publication won live ↔ won = true ∧ live = true := by
  cases won <;> cases live <;> decide

/-- Start from an actual Web permission command edit at its exact index.
    If this is still the parent's last mode write at capture and the child's
    mode and approval pins survive until their respective tool reads,
    the policy handed to the adapter is the authorized parent mode. -/
theorem authorized_parent_to_child (env : WebPermissionCommand.Environment) (req : WebPermissionCommand.Request)
    (oid index : Nat) (m : String)
    (row : (WebPermissionCommand.trace env req).edits[index]? = some (oid,.sandbox m))
    (pre afterWrite childHistory mt atail : List E) (parentLast : ∀ e ∈ afterWrite, escalationModeEvent e.tag = false)
    (name : Option String) (named structured : Bool) (n : Nat)
    (f : Escalation.Family) (p : Escalation.Policy) (c : Escalation.Call) (a : Escalation.Args)
    (d : Escalation.Decision) (out : Escalation.Policy) (agent : c.agent.isSome = true)
    (noMode : ∀ e ∈ mt, escalationModeEvent e.tag = false)
    (noPolicy : ∀ e ∈ atail, escalationPolicyEvent e.tag = false) :
    let suffix_ := (commandModeAt oid env req index).toList ++ afterWrite
    let cap := captureAt name true true pre suffix_
    let seeded := childHistory ++ seedRows cap
    "agentEnter" ∈ returned named true structured cap n →
    (tool f p c a d seeded mt seeded atail).output = some out →
    out.mode = m ∧ (returned named true structured cap n).take (setup named true structured cap).length =
        setup named true structured cap ∧
      (env.owner = true ∨ (env.available = true ∧ ∃ i,
        Remote.permittedAt (env.policy req) WebPermissionCommand.endpoint i (Remote.session req.sid))) ∧
      ∃ live objectName b, env.lookup req.sid = some live ∧ oid = live.objectId ∧
        (WebPermissionCommand.trace env req).start = some (oid,objectName) ∧
        Presets.resolve env.presets env.auto (JsText.trim objectName) = some b ∧ b.sandbox = m := by
  dsimp only
  intro registered sent
  have hit : commandModeAt oid env req index = some (modeRecord m) := by simp [commandModeAt,row]
  rw [hit] at registered sent ⊢
  obtain ⟨standing,live,objectName,b,lookup,ident,start,auth,selectedBundle,value⟩ :=
    command_standing env req oid m (List.mem_of_getElem? row) pre (modeRecord m::afterWrite) pre afterWrite rfl parentLast
  rw [selected_replay] at standing
  have bound := child_tool_bound name pre (modeRecord m::afterWrite) childHistory mt atail f p c a d out agent noMode noPolicy sent
  rw [standing] at bound
  exact ⟨bound,registered_after_all_setup _ _ _ _ _ registered,auth,live,objectName,b,lookup,ident,start,selectedBundle,value⟩


/-- The permission service translates its selected writes into journal events
    when the agent store serially announces agent/created. -/
def permissionRow : Presets.Event → E
  | .sandbox m => ⟨dsRow0,m,""⟩
  | .policy p => ⟨dsRow1,"",p⟩
  | .preset _ => ⟨dsRow2,"",""⟩
  | .endSeed => ⟨"session/end-seed","",""⟩
  | .unrelated => ⟨"other","",""⟩

def createdRows (entries : List (String × Presets.Bundle)) (auto admit : Bool)
    (defaults : Presets.Bundle) (defaultName : String) (s : Presets.State) :=
  (Presets.pin entries auto admit defaults defaultName s).map permissionRow

theorem creation_keeps_delegation (entries : List (String × Presets.Bundle)) (auto admit : Bool)
    (defaults : Presets.Bundle) (defaultName : String) (name sandbox : Option String) (seeded : Bool)
    (allowed : name = some "auto" → (auto && admit) = true) :
    let xs := createdRows entries auto admit defaults defaultName ⟨name,sandbox,some "never",seeded⟩
    xs.foldl mode sandbox = some (sandbox.getD defaults.sandbox) ∧
      xs.foldl policy (some "never") = some "never" := by
  have ok : ¬ (name = some "auto" ∧ (!(auto && admit)) = true) := by
    rintro ⟨isAuto,fail⟩; rw [allowed isAuto] at fail; contradiction
  unfold createdRows Presets.pin
  simp only [ok,ite_false,Option.isNone_some,Bool.and_false,Bool.false_and,Bool.false_eq_true]
  split <;> cases sandbox <;> exact ⟨rfl,rfl⟩

theorem announced_child_tool (name preset : Option String) (parentA parentB childHistory mt atail : List E)
    (entries : List (String × Presets.Bundle)) (auto admit seeded : Bool) (defaults : Presets.Bundle)
    (defaultName : String) (allowed : preset = some "auto" → (auto && admit) = true)
    (f : Escalation.Family) (p : Escalation.Policy) (c : Escalation.Call) (a : Escalation.Args)
    (d : Escalation.Decision) (out : Escalation.Policy) (agent : c.agent.isSome = true)
    (noMode : ∀ e ∈ mt, escalationModeEvent e.tag = false) (noPolicy : ∀ e ∈ atail, escalationPolicyEvent e.tag = false) :
    let cap := captureAt name true true parentA parentB
    let setupLog := childHistory ++ seedRows cap
    let standing := ((parentA++parentB).foldl mode none).or (childHistory.foldl mode none)
    let pins := createdRows entries auto admit defaults defaultName ⟨preset,standing,some "never",seeded⟩
    (tool f p c a d (setupLog++pins) mt (setupLog++pins) atail).output = some out →
      out.mode = standing.getD defaults.sandbox := by
  dsimp only
  let cap := captureAt name true true parentA parentB
  let standing := ((parentA++parentB).foldl mode none).or (childHistory.foldl mode none)
  let pins := createdRows entries auto admit defaults defaultName ⟨preset,standing,some "never",seeded⟩
  have modeAt : (childHistory++seedRows cap).foldl mode none = standing := by
    rw [List.foldl_append,(seed_folds cap (childHistory.foldl mode none) none).1,captured_history]
  have policyAt : (childHistory++seedRows cap).foldl policy none = some "never" := by
    rw [List.foldl_append,(seed_folds cap none (childHistory.foldl policy none)).2]; rfl
  obtain ⟨m,q⟩ := creation_keeps_delegation entries auto admit defaults defaultName preset standing seeded allowed
  have M : pins.foldl mode standing = some (standing.getD defaults.sandbox) := m
  have Q : pins.foldl policy (some "never") = some "never" := q
  have keepM (v : Option String) := unchanged mode v mt (by intro e he old; simp [mode,noMode e he])
  have keepP (v : Option String) := unchanged policy v atail (by intro e he old; simp [policy,noPolicy e he])
  intro sent
  have result := independent_cuts f p c a d ((childHistory++seedRows cap)++pins) mt
    ((childHistory++seedRows cap)++pins) atail out agent sent
  simp only [List.foldl_append] at modeAt policyAt
  simp only [List.foldl_append,keepM,keepP,modeAt,policyAt,M,Q,Option.getD_some] at result
  rcases result with done_ | ⟨_,_,_,_,_,grant,_⟩
  · exact done_
  · exact False.elim (grant.2.2.2.1 rfl)


/-- One statement covering a committed and authorized Web edit, the parent's
    capture, the child's registration, the default creation hook, and the
    eventual tool policy. Other events may separate all these observations. -/
theorem web_edit_through_announcement (env : WebPermissionCommand.Environment) (req : WebPermissionCommand.Request)
    (oid index : Nat) (m : String) (edit : (WebPermissionCommand.trace env req).edits[index]? = some (oid,.sandbox m))
    (pre tail history mt atail : List E) (lastWrite : ∀ e ∈ tail, escalationModeEvent e.tag = false)
    (name preset : Option String) (named structured : Bool) (n : Nat)
    (entries : List (String × Presets.Bundle)) (auto admit seeded : Bool) (defaults : Presets.Bundle)
    (defaultName : String) (allowed : preset = some "auto" → (auto && admit) = true)
    (f : Escalation.Family) (p : Escalation.Policy) (c : Escalation.Call) (a : Escalation.Args)
    (d : Escalation.Decision) (out : Escalation.Policy) (agent : c.agent.isSome = true)
    (noMode : ∀ e ∈ mt, escalationModeEvent e.tag = false)
    (noPolicy : ∀ e ∈ atail, escalationPolicyEvent e.tag = false) :
    let suffix_ := (commandModeAt oid env req index).toList ++ tail
    let cap := captureAt name true true pre suffix_
    let log := history ++ seedRows cap
    let pins := createdRows entries auto admit defaults defaultName ⟨preset,log.foldl mode none,some "never",seeded⟩
    "agentEnter" ∈ returned named true structured cap n →
    (tool f p c a d (log++pins) mt (log++pins) atail).output = some out →
    out.mode = m ∧
      (returned named true structured cap n).take (setup named true structured cap).length = setup named true structured cap ∧
      (env.owner = true ∨ (env.available = true ∧ ∃ i,
        Remote.permittedAt (env.policy req) WebPermissionCommand.endpoint i (Remote.session req.sid))) ∧
      ∃ live commandName bundle, env.lookup req.sid = some live ∧ live.objectId = oid ∧
        (WebPermissionCommand.trace env req).start = some (oid,commandName) ∧
        Presets.resolve env.presets env.auto (JsText.trim commandName) = some bundle ∧ bundle.sandbox = m := by
  dsimp only
  have hit : commandModeAt oid env req index = some (modeRecord m) := by simp [commandModeAt,edit]
  rw [hit]
  intro entered sent
  let cap := captureAt name true true pre (modeRecord m::tail)
  obtain ⟨standing,live,nm,b,lookup,ident,start,auth,resolve,value⟩ :=
    command_standing env req oid m (List.mem_of_getElem? edit) pre (modeRecord m::tail) pre tail rfl lastWrite
  rw [selected_replay] at standing
  have inherited : (history++seedRows cap).foldl mode none =
      ((pre++modeRecord m::tail).foldl mode none).or (history.foldl mode none) := by
    rw [List.foldl_append,(seed_folds cap (history.foldl mode none) none).1,captured_history]
  let post := fun (v : Option String) => history++seedRows cap++createdRows entries auto admit defaults defaultName
    ⟨preset,v,some "never",seeded⟩
  change (tool f p c a d (post ((history++seedRows cap).foldl mode none)) mt
    (post ((history++seedRows cap).foldl mode none)) atail).output = some out at sent
  rw [inherited] at sent
  have bound := announced_child_tool name preset pre (modeRecord m::tail) history mt atail entries auto admit seeded
    defaults defaultName allowed f p c a d out agent noMode noPolicy sent
  rw [standing] at bound
  exact ⟨bound,registered_after_all_setup _ _ _ _ _ entered,auth,live,nm,b,lookup,ident.symm,start,resolve,value⟩


end HarnessSecurity.ChildStart
