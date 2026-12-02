import Approval
import «EscalationProgram.types»

namespace HarnessSecurity.Escalation
open Pure

/-- Values at the typed projection boundary. Only the matching event's field
is read; message and tool-result data can take arbitrary values. -/
structure Event where
  tag : String
  mode : String
  policy : String
  deriving Repr, DecidableEq

structure Saved where
  mode : Option String := none
  policy : Option String := none
  deriving Repr, DecidableEq

def step (s : Saved) (e : Event) : Saved :=
  ⟨if escalationModeEvent e.tag then some e.mode else s.mode,
   if escalationPolicyEvent e.tag then some e.policy else s.policy⟩

def relevant (e : Event) := escalationModeEvent e.tag || escalationPolicyEvent e.tag

theorem replay_only_policy_rows (s : Saved) (es : List Event) :
    es.foldl step s = (es.filter relevant).foldl step s := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    cases m : escalationModeEvent e.tag <;> cases p : escalationPolicyEvent e.tag <;>
      simp [relevant,m,p,step,ih]

structure Policy where
  mode : String
  workspaceRoot : String
  extra : Option (List String)
  sessionId : Option String
  deriving Repr, DecidableEq

inductive Family | bash | pwsh | file | ptc deriving DecidableEq, Repr

structure Call where
  agent : Option Nat
  toolName : String
  callId : String
  deriving Repr, DecidableEq

structure Ask where
  call : Call
  target : String
  reason : String
  deriving Repr, DecidableEq

structure Args where
  desired : Option String
  justification : Option String
  /-- Result of JS trim on the justification at the adapter boundary. -/
  blank : Bool

structure Decision where
  service : Bool
  policy : String
  early : Bool
  race : Bool
  threw : Bool
  raw : String
  /-- The open-turn audit request and both required appends can complete. -/
  auditOK : Bool

structure Result where
  asked : Option Ask := none
  output : Option Policy := none

def question (c : Call) (mode why : String) : Ask := ⟨c,mode,"escalate sandbox to " ++ mode ++ ": " ++ why⟩

def decide (p : Policy) (c : Call) (d : Decision) (target why : String) : Result :=
  if target = p.mode then ⟨none,some p⟩
  else if escalationWider p.mode target && d.service && c.agent.isSome then
    let a := question c target why
    let reply := Approval.answer d.policy d.raw d.early d.race d.threw
    ⟨some a, if d.auditOK && escalationGranted reply then some {p with mode := target} else none⟩
  else {}

inductive Route | standing | reject | review (target why : String) deriving DecidableEq

private def allowsBlank : Family → Bool
  | .bash | .file => true
  | .pwsh | .ptc => false

def route (f : Family) (p : Policy) (a : Args) : Route :=
  match a.desired,a.justification with
  | none,none => .standing
  | none,some _ => if allowsBlank f && a.blank then .standing else .reject
  | some mode,why =>
    if mode = p.mode && allowsBlank f then .standing else
    match why with
    | none => .reject
    | some text => if a.blank then .reject else .review mode text

/-- Entered tools on a confining composition, with ordinary argument validation
successful. output is the policy at the adapter boundary, before any OS call. -/
def apply (f : Family) (p : Policy) (c : Call) (a : Args) (d : Decision) : Result :=
  match route f p a with
  | .standing => ⟨none,some p⟩
  | .reject => {}
  | .review target why => decide p c d target why

private theorem review_inputs (f : Family) (p : Policy) (a : Args) (t w : String)
    (r : route f p a = .review t w) :
    a.desired = some t ∧ a.justification = some w ∧ a.blank = false := by
  rcases a with ⟨m,j,b⟩
  cases m <;> cases j <;> cases b <;> cases f <;> simp [route,allowsBlank] at r ⊢
  all_goals (try split at r) <;> simp_all

def admitted (c : Call) (d : Decision) := d.service = true ∧ c.agent.isSome = true ∧
  d.auditOK = true ∧ d.policy ≠ "never" ∧ d.early = false ∧ d.race = false ∧
  d.threw = false ∧ d.raw = "allowed-once"

private theorem granted_iff (d : Decision) :
    escalationGranted (Approval.answer d.policy d.raw d.early d.race d.threw) = true ↔
    d.early = false ∧ d.policy ≠ "never" ∧ d.race = false ∧ d.threw = false ∧ d.raw = "allowed-once" := by
  exact Approval.service_grant_iff _ _ _ _ _

private theorem decide_wider (p : Policy) (c : Call) (d : Decision) (target why : String)
    (out : Policy) (changed : out.mode ≠ p.mode) (sent : (decide p c d target why).output = some out) :
    escalationWider p.mode target = true ∧ admitted c d ∧
    (decide p c d target why).asked = some (question c target why) ∧ out = {p with mode := target} := by
  by_cases same : target = p.mode
  · simp [decide,same] at sent
    exact False.elim (changed (congrArg Policy.mode sent.symm))
  · by_cases gated : (escalationWider p.mode target && d.service && c.agent.isSome) = true
    · by_cases approved : (d.auditOK && escalationGranted (Approval.answer d.policy d.raw d.early d.race d.threw)) = true
      · simp [decide,same,gated,approved] at sent
        have gates := Bool.and_eq_true_iff.mp gated
        have chk := Bool.and_eq_true_iff.mp approved
        have svc := granted_iff d |>.mp chk.2
        refine ⟨(Bool.and_eq_true_iff.mp gates.1).1,?_,by simp [decide,same,gated],sent.symm⟩
        exact ⟨(Bool.and_eq_true_iff.mp gates.1).2,gates.2,chk.1,svc.2.1,svc.1,svc.2.2⟩
      · simp [decide,same,gated,approved] at sent
    · simp [decide,same,gated] at sent

theorem changed_requires_approval (f : Family) (p : Policy) (c : Call) (a : Args) (d : Decision)
    (out : Policy) (sent : (apply f p c a d).output = some out) (changed : out.mode ≠ p.mode) :
    ∃ why, a.desired = some out.mode ∧ a.justification = some why ∧ a.blank = false ∧
      escalationWider p.mode out.mode = true ∧ admitted c d ∧
      (apply f p c a d).asked = some (question c out.mode why) ∧
      out.workspaceRoot = p.workspaceRoot ∧ out.extra = p.extra ∧ out.sessionId = p.sessionId := by
  cases h : route f p a with
  | standing =>
    simp [apply,h] at sent
    exact False.elim (changed (congrArg Policy.mode sent.symm))
  | reject => simp [apply,h] at sent
  | review target why =>
    obtain ⟨m,j,b⟩ := review_inputs _ _ _ _ _ h
    have send : (decide p c d target why).output = some out := by simpa [apply,h] using sent
    obtain ⟨w,grant,asked,eq⟩ := decide_wider _ _ _ _ _ _ changed send
    subst out
    exact ⟨why,m,j,b,w,grant,by simpa [apply,h] using asked,rfl,rfl,rfl⟩

def savedFor (c : Call) (log : List Event) : Saved :=
  if c.agent.isSome then log.foldl step {} else {}

def fromHistory (f : Family) (p : Policy) (c : Call) (a : Args) (d : Decision)
    (log : List Event) : Result :=
  let s := savedFor c log
  apply f {p with mode := s.mode.getD p.mode} c a {d with policy := s.policy.getD d.policy}

theorem transcript_cannot_widen (f : Family) (p : Policy) (c : Call) (a : Args) (d : Decision)
    (xs ys : List Event) (same : xs.filter relevant = ys.filter relevant) :
    fromHistory f p c a d xs = fromHistory f p c a d ys := by
  unfold fromHistory savedFor
  rw [replay_only_policy_rows _ xs,replay_only_policy_rows _ ys,same]

private theorem mode_origin (es : List Event) (s : Saved) (m : String)
    (stored : (es.foldl step s).mode = some m) :
    s.mode = some m ∨ ∃ e ∈ es, e.tag = "sandbox/mode" ∧ e.mode = m := by
  induction es generalizing s with
  | nil => exact Or.inl stored
  | cons e es ih =>
    rcases ih (step s e) stored with prev | ⟨v,hv,tag,value⟩
    · by_cases tag : e.tag = "sandbox/mode"
      · exact Or.inr ⟨e,by simp,tag,by simpa [step,escalationModeEvent,tag] using prev⟩
      · exact Or.inl (by simpa [step,escalationModeEvent,tag] using prev)
    · exact Or.inr ⟨v,List.mem_cons_of_mem e hv,tag,value⟩

/-- Exhaustive mode provenance for the actual selected session history.
The first two alternatives represent standing authority; the last represents
a per-call widening with a bound, successful question. -/
theorem backend_mode_origin (f : Family) (p : Policy) (c : Call) (a : Args) (d : Decision)
    (log : List Event) (out : Policy) (sent : (fromHistory f p c a d log).output = some out) :
    let s := savedFor c log
    let standing := s.mode.getD p.mode
    (out.mode = p.mode ∧ s.mode = none) ∨
    (out.mode = standing ∧ ∃ e ∈ log, e.tag = "sandbox/mode" ∧ e.mode = out.mode) ∨
    (∃ why, a.desired = some out.mode ∧ a.justification = some why ∧
      escalationWider standing out.mode = true ∧ admitted c {d with policy := s.policy.getD d.policy} ∧
      (fromHistory f p c a d log).asked = some (question c out.mode why) ∧
      out.workspaceRoot = p.workspaceRoot ∧ out.extra = p.extra ∧ out.sessionId = p.sessionId) := by
  dsimp only
  by_cases same : out.mode = (savedFor c log).mode.getD p.mode
  · cases h : (savedFor c log).mode with
    | none => exact Or.inl ⟨by simpa [h] using same,rfl⟩
    | some m =>
      have live : c.agent.isSome = true := by
        cases g : c.agent.isSome <;> simp_all [savedFor]
      have stored : (log.foldl step {}).mode = some m := by simpa [savedFor,live] using h
      obtain ⟨e,mem,tag,val⟩ := (mode_origin log {} m stored).resolve_left (by simp)
      exact Or.inr (Or.inl ⟨by simpa [h] using same,e,mem,tag,val.trans (by simpa [h] using same.symm)⟩)
  · obtain ⟨why,mode,just,_,wide,accept,asked,root,extra,id⟩ :=
      changed_requires_approval f {p with mode := (savedFor c log).mode.getD p.mode} c a
        {d with policy := (savedFor c log).policy.getD d.policy} out sent same
    exact Or.inr (Or.inr ⟨why,mode,just,wide,accept,asked,root,extra,id⟩)

structure Management where
  asked : Option Ask
  entered : Bool

/-- The plugin manager consumes no sandbox policy argument. Observe the
branch reaching the manager lookup after the final cancellation check. -/
def manager (p : Policy) (c : Call) (d : Decision) (encoded : String) (cancelled : Bool) : Management :=
  let r := decide p c d "danger-full-access" (escalationManagerReason encoded)
  ⟨r.asked, !cancelled && r.output.isSome⟩

theorem manager_entry_iff (p : Policy) (c : Call) (d : Decision) (encoded : String) (cancelled : Bool) :
    (manager p c d encoded cancelled).entered = true ↔ cancelled = false ∧
      (p.mode = "danger-full-access" ∨
        (escalationWider p.mode "danger-full-access" = true ∧ admitted c d ∧
        (manager p c d encoded cancelled).asked = some (question c "danger-full-access" (escalationManagerReason encoded)))) := by
  by_cases same : "danger-full-access" = p.mode
  · simp [manager,decide,same]
  · have ne := Ne.symm same
    by_cases gated : (escalationWider p.mode "danger-full-access" && d.service && c.agent.isSome) = true
    · simp [manager,decide,same,ne,gated,admitted,granted_iff]
      simp at gated
      grind
    · simp [manager,decide,same,ne,gated,admitted]

end HarnessSecurity.Escalation
