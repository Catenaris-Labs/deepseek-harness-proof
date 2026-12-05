import Escalation
import ShellLaunchData
import «ShellLaunchProgram.types»

namespace HarnessSecurity.ShellLaunch
open ShellLaunchData Escalation

structure Backend where
  runner : String
  enforcement : String
  deriving BEq, DecidableEq

/-- Outer none means no cached verdict. A completed negative probe is cached;
a probe that threw has no verdict. -/
abbrev Cache := Option (Option Backend)
abbrev Probe := String → Option String

def probeChain (probe : Probe) : List String → Cache
  | [] => some none
  | r::rs => do
    let level ← probe r
    if Pure.shellUsable level then return some ⟨r,level⟩ else probeChain probe rs

def choose (platform : String) (probe : Probe) : Cache :=
  match chain platform with
  | [] => some none
  | first::rest => if Pure.shellSole rest.length then some (some ⟨first,strength first⟩)
    else probeChain probe (first::rest)

def select (platform : String) (probe : Probe) (cache : Cache) : Cache :=
  match cache with
  | some previous => some previous
  | none => choose platform probe

theorem cached_verdict (platform : String) (probe : Probe) (v : Option Backend) :
    select platform probe (some v) = some v := rfl

private theorem probe_member (probe : Probe) (rs : List String) (b : Backend)
    (hit : probeChain probe rs = some (some b)) : b.runner ∈ rs ∧ probe b.runner = some b.enforcement := by
  induction rs with
  | nil => simp [probeChain] at hit
  | cons r rs ih =>
    cases h : probe r with
    | none => simp [probeChain,h] at hit
    | some level =>
      by_cases usable : Pure.shellUsable level = true
      · simp [probeChain,h,usable] at hit
        subst b
        exact ⟨by simp,h⟩
      · have tail := ih (by simpa [probeChain,h,usable] using hit)
        exact ⟨List.mem_cons_of_mem _ tail.1,tail.2⟩

theorem chosen_platform (platform : String) (probe : Probe) (b : Backend)
    (hit : choose platform probe = some (some b)) : b.runner ∈ chain platform := by
  cases h : chain platform with
  | nil => simp [choose,h] at hit
  | cons first rest =>
    by_cases sole : Pure.shellSole rest.length = true
    · simp [choose,h,sole] at hit
      subst b
      simp
    · exact (probe_member probe _ b (by simpa [choose,h,sole] using hit)).1

structure Command where
  text : String
  cwd : String
  pwshExe : String

def inner (platform : String) (cmd : Command) :=
  if Pure.shellWindows platform then pwsh cmd.pwshExe cmd.text else bash cmd.text

def family (platform : String) : Family := if Pure.shellWindows platform then .pwsh else .bash

structure Host where
  platform : String
  probe : Probe
  canonical : String → Option String
  /-- Runner executable and profile arguments for the indicated backend and
  canonical policy. May fail, including during Windows grant preparation. -/
  profile : Backend → Policy → Option (List String)

structure Timing where
  /-- Preparation reached the provider's canonicalization step. -/
  prepare : Bool
  /-- The prepared argv won the race and passed both post-prepare abort checks. -/
  deliver : Bool

inductive Authority
  | direct
  | confined (b : Backend) (policy : Policy)
  deriving DecidableEq

structure Spawn where
  authority : Authority
  argv : List String
  cwd : String
  deriving DecidableEq

structure Result where
  cache : Cache
  spawn : Option Spawn

def prepared (h : Host) (p : Policy) (cmd : Command) (cache : Cache) (time : Timing) : Result :=
  if Pure.shellDirect p.mode then ⟨cache,some ⟨.direct,inner h.platform cmd,cmd.cwd⟩⟩ else
  if !time.prepare then ⟨cache,none⟩ else
  match h.canonical p.workspaceRoot with
  | none => ⟨cache,none⟩
  | some root =>
    let effective := {p with workspaceRoot := root}
    let selected := select h.platform h.probe cache
    let spawn := do
      let verdict ← selected
      let b ← verdict
      let profile ← h.profile b effective
      guard time.deliver
      return ⟨Authority.confined b effective,wrap profile (inner h.platform cmd),cmd.cwd⟩
    ⟨selected,spawn⟩

def tool (h : Host) (p : Policy) (call : Call) (args : Args) (d : Decision) (log : List Event)
    (cmd : Command) (cache : Cache) (time : Timing) : Result :=
  match (fromHistory (family h.platform) p call args d log).output with
  | none => ⟨cache,none⟩
  | some approved => prepared h approved cmd cache time

theorem confined_iff (h : Host) (p : Policy) (cmd : Command) (cache : Cache) (time : Timing) (sp : Spawn)
    (limited : p.mode ≠ "danger-full-access") :
    (prepared h p cmd cache time).spawn = some sp ↔
    time.prepare = true ∧ ∃ root b profile,
      h.canonical p.workspaceRoot = some root ∧ select h.platform h.probe cache = some (some b) ∧
      h.profile b {p with workspaceRoot := root} = some profile ∧ time.deliver = true ∧
      sp = ⟨.confined b {p with workspaceRoot := root},wrap profile (inner h.platform cmd),cmd.cwd⟩ := by
  cases time with
  | mk entered delivered =>
    cases entered <;> simp [prepared,Pure.shellDirect,limited]
    cases cr : h.canonical p.workspaceRoot with
    | none => simp
    | some root =>
      cases sel : select h.platform h.probe cache with
      | none => simp
      | some v =>
        cases v with
        | none => simp
        | some b =>
          cases prof : h.profile b {p with workspaceRoot := root} <;> cases delivered <;>
            simp [prof,eq_comm]

theorem direct_iff (h : Host) (p : Policy) (cmd : Command) (cache : Cache) (time : Timing) (sp : Spawn)
    (direct : sp.authority = .direct) :
    (prepared h p cmd cache time).spawn = some sp ↔
      p.mode = "danger-full-access" ∧ sp.argv = inner h.platform cmd ∧ sp.cwd = cmd.cwd := by
  by_cases full : p.mode = "danger-full-access"
  · cases sp with
    | mk a argv cwd =>
      change a = .direct at direct
      subst a
      simp [prepared,Pure.shellDirect,full,eq_comm]
  · simp only [full,false_and,iff_false]
    intro hit
    obtain ⟨_,root,b,profile,_,_,_,_,eq⟩ := (confined_iff _ _ _ _ _ _ full).mp hit
    simp [eq] at direct

/-- Direct inner-shell handoff from a restricted session requires a successful
escalation for this same call. The question, reason, tool name, actor and call
identifier come from the existing per-call approval proof. -/
theorem direct_requires_approval (h : Host) (p : Policy) (call : Call) (args : Args) (d : Decision)
    (log : List Event) (cmd : Command) (cache : Cache) (time : Timing) (sp : Spawn)
    (limited : (savedFor call log).mode.getD p.mode ≠ "danger-full-access")
    (sent : (tool h p call args d log cmd cache time).spawn = some sp) (direct : sp.authority = .direct) :
    ∃ why, args.desired = some "danger-full-access" ∧ args.justification = some why ∧ args.blank = false ∧
      admitted call {d with policy := (savedFor call log).policy.getD d.policy} ∧
      (fromHistory (family h.platform) p call args d log).asked = some (question call "danger-full-access" why) ∧
      sp.argv = inner h.platform cmd ∧ sp.cwd = cmd.cwd := by
  cases out : (fromHistory (family h.platform) p call args d log).output with
  | none => simp [tool,out] at sent
  | some approved =>
    have facts := (direct_iff h approved cmd cache time sp direct).mp (by simpa [tool,out] using sent)
    obtain ⟨why,m,j,nb,_,auth,ask,_⟩ := changed_requires_approval (family h.platform)
      {p with mode := (savedFor call log).mode.getD p.mode} call args
      {d with policy := (savedFor call log).policy.getD d.policy} approved out
      (by simpa [facts.1] using Ne.symm limited)
    exact ⟨why,facts.1 ▸ m,j,nb,auth,facts.1 ▸ ask,facts.2⟩

def deliveredMode : Authority → String
  | .direct => "danger-full-access"
  | .confined _ policy => policy.mode

theorem prepared_mode (h : Host) (p : Policy) (cmd : Command) (cache : Cache) (time : Timing)
    (sp : Spawn) (sent : (prepared h p cmd cache time).spawn = some sp) :
    deliveredMode sp.authority = p.mode := by
  by_cases full : p.mode = "danger-full-access"
  · simp [prepared,Pure.shellDirect,full] at sent
    subst sp
    exact full.symm
  · obtain ⟨_,_,_,_,_,_,_,_,eq⟩ := (confined_iff _ _ _ _ _ _ full).mp sent
    rw [eq]
    rfl

theorem changed_handoff_requires_approval (h : Host) (p : Policy) (c : Call) (a : Args) (d : Decision)
    (log : List Event) (cmd : Command) (cache : Cache) (time : Timing) (sp : Spawn)
    (sent : (tool h p c a d log cmd cache time).spawn = some sp)
    (changed : deliveredMode sp.authority ≠ (savedFor c log).mode.getD p.mode) :
    ∃ why, a.desired = some (deliveredMode sp.authority) ∧ a.justification = some why ∧ a.blank = false ∧
      Pure.escalationWider ((savedFor c log).mode.getD p.mode) (deliveredMode sp.authority) = true ∧
      admitted c {d with policy := (savedFor c log).policy.getD d.policy} ∧
      (fromHistory (family h.platform) p c a d log).asked = some (question c (deliveredMode sp.authority) why) := by
  cases out : (fromHistory (family h.platform) p c a d log).output with
  | none => simp [tool,out] at sent
  | some approved =>
    have mode := prepared_mode h approved cmd cache time sp (by simpa [tool,out] using sent)
    rw [mode] at changed ⊢
    obtain ⟨why,target,reason,nb,wide,auth,ask,_⟩ := changed_requires_approval (family h.platform)
      {p with mode := (savedFor c log).mode.getD p.mode} c a
      {d with policy := (savedFor c log).policy.getD d.policy} approved out changed
    exact ⟨why,target,reason,nb,wide,auth,ask⟩

theorem cached_unavailable_refuses (h : Host) (p : Policy) (cmd : Command) (time : Timing)
    (restricted : p.mode ≠ "danger-full-access") : (prepared h p cmd (some none) time).spawn = none := by
  cases result : (prepared h p cmd (some none) time).spawn with
  | none => rfl
  | some sp =>
    obtain ⟨_,_,_,_,_,selected,_⟩ := (confined_iff _ _ _ _ _ _ restricted).mp result
    simp [select] at selected

def validCache (platform : String) (cache : Cache) : Prop :=
  ∀ b, cache = some (some b) → b.runner ∈ chain platform

private theorem prepared_cache (h : Host) (p : Policy) (cmd : Command) (cache : Cache) (time : Timing)
    (valid : validCache h.platform cache) : validCache h.platform (prepared h p cmd cache time).cache := by
  intro b found
  unfold prepared at found
  split at found
  · exact valid b found
  split at found
  · exact valid b found
  split at found
  · exact valid b found
  · cases cache with
    | none => exact chosen_platform _ _ _ found
    | some v => exact valid b found

/-- The platform is fixed for one provider lifetime; probes, preparation
outcomes, command and policy may vary independently on every call. -/
structure Invocation where
  probe : Probe
  policy : Policy
  cmd : Command
  timing : Timing

def after (h : Host) (cache : Cache) (calls : List Invocation) :=
  calls.foldl (fun c i => (prepared {h with probe := i.probe} i.policy i.cmd c i.timing).cache) cache

theorem history_cache (h : Host) (calls : List Invocation) :
    validCache h.platform (after h none calls) := by
  suffices all : ∀ c, validCache h.platform c → validCache h.platform (after h c calls) by
    exact all none (by simp [validCache])
  intro c valid
  induction calls generalizing c with
  | nil => exact valid
  | cons i rest ih => exact ih _ (prepared_cache {h with probe := i.probe} _ _ _ _ valid)

theorem stock_confined_handoff (h : Host) (past : List Invocation) (p : Policy) (cmd : Command)
    (time : Timing) (sp : Spawn) (limited : p.mode ≠ "danger-full-access")
    (hit : (prepared h p cmd (after h none past) time).spawn = some sp) :
    ∃ root b profile, b.runner ∈ chain h.platform ∧
      h.canonical p.workspaceRoot = some root ∧ h.profile b {p with workspaceRoot := root} = some profile ∧
      sp = ⟨.confined b {p with workspaceRoot := root},profile ++ ["--"] ++ inner h.platform cmd,cmd.cwd⟩ := by
  obtain ⟨_,root,b,profile,cr,sel,plan,_,eq⟩ := (confined_iff _ _ _ _ _ _ limited).mp hit
  have valid := history_cache h past
  cases cache : after h none past with
  | none =>
    rw [cache] at sel
    exact ⟨root,b,profile,chosen_platform _ _ _ sel,cr,plan,eq⟩
  | some v =>
    rw [cache] at sel
    exact ⟨root,b,profile,valid b (cache.trans sel),cr,plan,eq⟩

end HarnessSecurity.ShellLaunch
