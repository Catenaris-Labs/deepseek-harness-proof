import WebApproval
import Waterfall
import «ApprovalProfileProgram.types»

namespace HarnessSecurity.ApprovalProfile
open Pure WebApproval

def knownHost (packages : Array String) := packages.toList.filter fun name =>
  name == "@deepseek-ai/dsh-api-remotes" || name == "@deepseek-ai/dsh-acp" ||
  name == "@deepseek-ai/dsh-sdk-jsonrpc-server"

theorem shipped_hosts :
    knownHost profileWEB = ["@deepseek-ai/dsh-api-remotes"] ∧
    knownHost profileACP = ["@deepseek-ai/dsh-acp"] ∧
    knownHost profileSDK = ["@deepseek-ai/dsh-sdk-jsonrpc-server"] := by decide

structure Hook where
  bound : Nat
  context : Nat
  globalHook : Bool
  deriving DecidableEq, Repr

/-- Successful ask registrations number their fresh bound proxies locally. Two calls using
    the same unbound function allocate distinct proxies. The event name belongs to the disposer. -/
inductive Change
  | add (name : String) (context : Nat) (globalHook prepend : Bool)
  | remove (name : String) (bound : Nat)
  deriving Repr

structure Registry where
  fresh : Nat
  hooks : List Hook
  deriving Repr

def ask := "approval/request"

def step (s : Registry) : Change → Registry
  | .add name context globalHook prepend =>
    let h := ⟨s.fresh,context,globalHook⟩
    if name ≠ ask then s else
      ⟨s.fresh + 1, if approvalInsertion prepend = "unshift" then h :: s.hooks else s.hooks ++ [h]⟩
  | .remove name bound =>
    if name = ask then {s with hooks := s.hooks.eraseP (fun h => h.bound == bound)} else s

def replay (s : Registry) (changes : List Change) := changes.foldl step s

def eligible (hasFilter : Bool) (accepts : Nat → Bool) (h : Hook) :=
  wfSelect h.globalHook hasFilter (accepts h.context)

def snapshot (s : Registry) (hasFilter : Bool) (accepts : Nat → Bool) :=
  (s.hooks.filter (eligible hasFilter accepts)).map Hook.bound

def boot (packages : Array String) (webCtx : Nat) :=
  replay ⟨0,[]⟩ ((knownHost packages).map fun _ => Change.add ask webCtx false false)

theorem web_boot (context : Nat) : boot profileWEB context = ⟨1,[⟨0,context,false⟩]⟩ := by rfl

/-- Keep independent histories of bound identities. Their removal remains
    local even if another proxy wraps the same JS function on the same context. -/
def valid (s : Registry) : Prop :=
  (s.hooks.map Hook.bound).Nodup ∧ ∀ h ∈ s.hooks, h.bound < s.fresh

private theorem erase_ids (hooks : List Hook) (n : Nat) :
    (hooks.eraseP (fun h => h.bound == n)).map Hook.bound = (hooks.map Hook.bound).erase n := by
  induction hooks with
  | nil => rfl
  | cons h hs ih =>
    by_cases same : h.bound = n <;> simp [same,ih]

theorem step_valid (s : Registry) (op : Change) (ok : valid s) : valid (step s op) := by
  obtain ⟨unique,smaller⟩ := ok
  cases op with
  | remove name n =>
    by_cases asking : name = ask
    · simp only [step,asking,ite_true,valid,erase_ids]
      exact ⟨unique.erase _, fun h mem => smaller h (List.mem_of_mem_eraseP mem)⟩
    · simpa [step,asking,valid] using And.intro unique smaller
  | add name context globalHook prepend =>
    have absent : s.fresh ∉ s.hooks.map Hook.bound := by
      intro mem
      obtain ⟨h,member,equal⟩ := List.mem_map.mp mem
      exact (Nat.ne_of_lt (smaller h member)) equal
    by_cases asking : name = ask <;> cases prepend <;>
      simp [step,asking,approvalInsertion,valid,List.nodup_append,unique,absent] <;> grind

theorem replay_valid (s : Registry) (ops : List Change) (ok : valid s) : valid (replay s ops) := by
  induction ops generalizing s with
  | nil => exact ok
  | cons op rest ih => exact ih (step s op) (step_valid s op ok)

def disposed (name : String) (id : Nat) : Change → Bool
  | .remove key bound => key == name && bound == id
  | _ => false

/-- Older live hooks retain their original context and global flag through
    any later registrations until their own ask disposer is called. -/
theorem old_hook_iff (s : Registry) (ops : List Change) (h : Hook)
    (ok : valid s) (old : h.bound < s.fresh) :
    h ∈ (replay s ops).hooks ↔ h ∈ s.hooks ∧ ∀ op ∈ ops, disposed ask h.bound op = false := by
  induction ops generalizing s with
  | nil => simp [replay]
  | cons op rest ih =>
    have later : h.bound < (step s op).fresh := by
      cases op with
      | add name ctx g p => by_cases eq : name = ask <;> simp [step,eq] <;> omega
      | remove name n => by_cases eq : name = ask <;> simp [step,eq,old]
    change h ∈ (replay (step s op) rest).hooks ↔ _
    rw [ih _ (step_valid s op ok) later]
    cases op with
    | add name context globalHook prepend =>
      by_cases eq : name = ask <;> cases prepend <;>
        simp [step,eq,disposed,approvalInsertion] <;> grind
    | remove name n =>
      by_cases eq : name = ask
      · subst name
        have filtered : s.hooks.eraseP (fun row => row.bound == n) = s.hooks.filter (fun row => row.bound != n) := by
          have nodup := ok.1
          generalize s.hooks = hs at nodup ⊢
          induction hs with
          | nil => rfl
          | cons hd tl ih =>
            simp only [List.map_cons,List.nodup_cons] at nodup
            by_cases matchId : hd.bound = n
            · simp [matchId]
              exact (List.filter_eq_self.mpr (fun row mem => by
                have away := fun e : row.bound = n => nodup.1 (List.mem_map.mpr ⟨row,mem,e.trans matchId.symm⟩)
                simpa using away)).symm
            · simp [matchId,ih nodup.2]
        simp [step,disposed,filtered]; tauto
      · simp [step,eq,disposed]

/-- Alternative handlers are parameterized by their returned completion on
    this schedule. Reflected function identities select the original Web listener. -/
def answerChain (a : Attempt) (web : Nat) (other : Nat → Completion → Completion) : List Nat → Completion
  | [] => .value webDefaultAnswer
  | id::tail =>
    let downstream := answerChain a web other tail
    if id = web then completion a.source downstream else other id downstream

def dispatchChain (a : Attempt) (ids : List Nat) (web : Nat) (other : Nat → Completion → Completion)
    (ticks : List Tick) (c : Checks) (log middle : List Lean.Json) (q : ApprovalLog.Ask) (ta td : Lean.Json) :=
  let events := ticks.filterMap (event (answerChain a web other ids))
  let rows := ApprovalRace.publish log middle q ta td c.turn c.asked c.decided
    (ApprovalRace.decide true c.early c.policy events)
  (rows.1,ApprovalRace.dispatch c.service c.agent rows.2 c.guardDenied c.caller c.late)

/-- The original proxy must survive, and every other actually eligible
    registration must be excluded. Unrelated or filtered registrations may remain. -/
theorem web_snapshot_iff (ctx : Nat) (changes : List Change) (hasFilter : Bool) (accepts : Nat → Bool) :
    let s := replay (boot profileWEB ctx) changes
    snapshot s hasFilter accepts = [0] ↔
      (∀ op ∈ changes, disposed ask 0 op = false) ∧ (hasFilter = false ∨ accepts ctx = true) ∧
      ∀ h ∈ s.hooks, eligible hasFilter accepts h = true → h.bound = 0 := by
  dsimp only
  let s := replay (boot profileWEB ctx) changes
  let web : Hook := ⟨0,ctx,false⟩
  have initial : valid (boot profileWEB ctx) := by simp [web_boot,valid]
  have unique := (replay_valid _ changes initial).1
  have webLive := old_hook_iff (boot profileWEB ctx) changes web initial (by simp [web,web_boot])
  have member (h : Hook) (m : h ∈ s.hooks) (id : h.bound = 0) : h = web := by
    have old := old_hook_iff (boot profileWEB ctx) changes h initial (by simp [web_boot,id])
    simpa [web_boot,web] using (old.mp m).1
  have once : (snapshot s hasFilter accepts).Nodup :=
    ((List.filter_sublist ..).map Hook.bound).nodup unique
  constructor
  · intro one
    have included : 0 ∈ snapshot s hasFilter accepts := by simp [s,one]
    obtain ⟨h,sel,id⟩ := List.mem_map.mp included
    obtain ⟨m,enabled⟩ := List.mem_filter.mp sel
    have eq := member h m id
    subst h
    refine ⟨(webLive.mp m).2,by simpa [web,eligible,wfSelect] using enabled,?_⟩
    intro h mem elig
    have inside : h.bound ∈ snapshot s hasFilter accepts := List.mem_map.mpr ⟨h,List.mem_filter.mpr ⟨mem,elig⟩,rfl⟩
    simpa [s,one] using inside
  · rintro ⟨live,selected,onlyWeb⟩
    have inside : 0 ∈ snapshot s hasFilter accepts := List.mem_map.mpr ⟨web,List.mem_filter.mpr
      ⟨webLive.mpr ⟨by simp [web_boot,web],live⟩,by simpa [eligible,web,wfSelect] using selected⟩,rfl⟩
    have allZero : ∀ n ∈ snapshot s hasFilter accepts, n = 0 := by
      rintro n mem; obtain ⟨h,m,rfl⟩ := List.mem_map.mp mem
      exact onlyWeb h (List.mem_filter.mp m).1 (List.mem_filter.mp m).2
    change snapshot s hasFilter accepts = [0]
    generalize snapshot s hasFilter accepts = ids at *
    cases ids with
    | nil => contradiction
    | cons hd tl =>
      have zero := allZero hd (by simp)
      subst hd
      cases tl with
      | nil => rfl
      | cons k tail => have eq := allZero k (by simp); simp_all

theorem registry_dispatch (a : Attempt) (ctx : Nat) (changes : List Change) (hasFilter : Bool)
    (accepts : Nat → Bool) (other : Nat → Completion → Completion) (ticks : List Tick) (c : Checks)
    (log middle : List Lean.Json) (q : ApprovalLog.Ask) (ta td : Lean.Json)
    (survives : ∀ op ∈ changes, disposed ask 0 op = false)
    (selected : hasFilter = false ∨ accepts ctx = true)
    (others : ∀ h ∈ (replay (boot profileWEB ctx) changes).hooks, eligible hasFilter accepts h = true → h.bound = 0) :
    dispatchChain a (snapshot (replay (boot profileWEB ctx) changes) hasFilter accepts) 0 other ticks c log middle q ta td =
      WebApproval.run (nativeTerminal a) ticks c log middle q ta td := by
  rw [(web_snapshot_iff ..).mpr ⟨survives,selected,others⟩]
  rfl

def birth (s : Registry) : Change → Option Hook
  | .add name ctx g _ => if name = ask then some ⟨s.fresh,ctx,g⟩ else none
  | .remove _ _ => none

private theorem step_member (s : Registry) (op : Change) (h : Hook) (mem : h ∈ (step s op).hooks) :
    h ∈ s.hooks ∨ birth s op = some h := by
  cases op with
  | add name ctx g prepend =>
    by_cases eq : name = ask <;> cases prepend <;> simp_all [birth,step,approvalInsertion] <;> grind
  | remove name id =>
    by_cases eq : name = ask
    · exact .inl (List.mem_of_mem_eraseP (by simpa only [step,eq,ite_true] using mem))
    · exact .inl (by simpa [step,eq] using mem)

/-- Recover the concrete registration position of every non-initial hook.
    Re-registering the same raw function never recreates a disposed proxy. -/
theorem registration_origin (s : Registry) (ops : List Change) (h : Hook)
    (ok : valid s) (mem : h ∈ (replay s ops).hooks) :
    h ∈ s.hooks ∨ ∃ pre op post, ops = pre ++ op :: post ∧ birth (replay s pre) op = some h ∧
      ∀ later ∈ post, disposed ask h.bound later = false := by
  induction ops generalizing s with
  | nil => exact .inl mem
  | cons op rest ih =>
    have next := step_valid s op ok
    rcases ih (step s op) next mem with now | ⟨pre,action,post,eq,new,live⟩
    · rcases step_member s op h now with old | born
      · exact .inl old
      · exact .inr ⟨[],op,rest,rfl,born,((old_hook_iff _ rest h next (next.2 h now)).mp mem).2⟩
    · exact .inr ⟨op :: pre,action,post,by simp [eq],new,live⟩

/-- State the audit premise on registration/disposal history alone, with no
    assumption on which callbacks appear in the final dispatch snapshot. -/
def retiredOrFiltered (s : Registry) (ops : List Change) (hasFilter : Bool) (accepts : Nat → Bool) : Prop :=
  ∀ pre op post h, ops = pre ++ op :: post → birth (replay s pre) op = some h →
    eligible hasFilter accepts h = true → ∃ later ∈ post, disposed ask h.bound later = true

private theorem only_web (ctx : Nat) (ops : List Change) (hasFilter : Bool) (accepts : Nat → Bool)
    (historyOK : retiredOrFiltered (boot profileWEB ctx) ops hasFilter accepts) :
    ∀ h ∈ (replay (boot profileWEB ctx) ops).hooks, eligible hasFilter accepts h = true → h.bound = 0 := by
  intro h mem enabled
  have validBoot : valid (boot profileWEB ctx) := by simp [web_boot,valid]
  rcases registration_origin _ ops h validBoot mem with initial | ⟨pre,op,post,eq,born,live⟩
  · simp [web_boot] at initial
    simp [initial]
  · obtain ⟨later,laterMem,removed⟩ := historyOK pre op post h eq born enabled
    simp [live later laterMem] at removed

private theorem empty_denies (a : Attempt) (other : Nat → Completion → Completion) (ticks : List Tick)
    (c : Checks) (log middle : List Lean.Json) (q : ApprovalLog.Ask) (ta td : Lean.Json) :
    (dispatchChain a [] 0 other ticks c log middle q ta td).2 ≠ true := by
  intro hit
  let done_ := ticks.filterMap (event (.value webDefaultAnswer))
  obtain ⟨pre,between,post,eq,_,_⟩ := ApprovalRace.dispatched_answer_origin log middle q ta td c.turn c.asked
    c.decided c.service c.agent c.early c.guardDenied c.caller c.late c.policy done_ hit
  have mem : ApprovalRace.Event.answer "allowed-once" ∈ done_ := by simp [eq]
  obtain ⟨tick,_,eventEq⟩ := List.mem_filterMap.mp mem
  cases tick <;> simp [event,webDefaultAnswer] at eventEq

/-- A dispatch itself proves the original Web callback was still registered
    and selected. Removing or filtering that callback leaves the native terminal. -/
theorem history_dispatch_owner (a : Attempt) (ctx : Nat) (ops : List Change) (hasFilter : Bool)
    (accepts : Nat → Bool) (other : Nat → Completion → Completion) (ticks : List Tick) (c : Checks)
    (log middle : List Lean.Json) (q : ApprovalLog.Ask) (ta td : Lean.Json)
    (historyOK : retiredOrFiltered (boot profileWEB ctx) ops hasFilter accepts)
    (hit : (dispatchChain a (snapshot (replay (boot profileWEB ctx) ops) hasFilter accepts) 0
      other ticks c log middle q ta td).2 = true) :
    (∀ op ∈ ops, disposed ask 0 op = false) ∧ (hasFilter = false ∨ accepts ctx = true) ∧
      forwarded a.scope ∧ ownerGrant a := by
  let s := replay (boot profileWEB ctx) ops
  let ids := snapshot s hasFilter accepts
  have unique := (replay_valid (boot profileWEB ctx) ops (by simp [web_boot,valid])).1
  have once : ids.Nodup := ((List.filter_sublist ..).map Hook.bound).nodup unique
  have allZero : ∀ n ∈ ids, n = 0 := by
    rintro n mem
    obtain ⟨h,both,rfl⟩ := List.mem_map.mp mem
    exact only_web ctx ops hasFilter accepts historyOK h (List.mem_filter.mp both).1 (List.mem_filter.mp both).2
  have present : ids ≠ [] := by
    intro none
    change (dispatchChain a ids 0 other ticks c log middle q ta td).2 = true at hit
    rw [none] at hit
    exact empty_denies a other ticks c log middle q ta td hit
  have one : ids = [0] := by
    cases eq : ids with
    | nil => contradiction
    | cons head tail =>
      have zero := allZero head (by simp [eq])
      subst head
      cases tail with
      | nil => rfl
      | cons k rest => have zero := allZero k (by simp [eq]); simp_all
  obtain ⟨active,selected,onlyWeb⟩ := (web_snapshot_iff ctx ops hasFilter accepts).mp one
  rw [registry_dispatch a ctx ops hasFilter accepts other ticks c log middle q ta td active selected onlyWeb] at hit
  exact ⟨active,selected,((native_dispatch_iff a ticks c log middle q ta td).mp hit).1,
    ((native_dispatch_iff a ticks c log middle q ta td).mp hit).2.1⟩

end HarnessSecurity.ApprovalProfile
