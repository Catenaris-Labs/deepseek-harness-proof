import ApprovalLifetime
import Checkpoint
import «WaterfallProgram.types»

namespace HarnessSecurity.Waterfall
open Pure ApprovalLifetime

structure Hook where
  label : String
  globalHook : Bool
  accepts : Bool

def selected (hasFilter : Bool) (hooks : List Hook) :=
  (hooks.filter (fun h => wfSelect h.globalHook hasFilter h.accepts)).map Hook.label

theorem callback_selected (h : Hook) (hs : List Hook) (hasFilter : Bool) (member : h ∈ hs) :
    h ∈ hs.filter (fun x => wfSelect x.globalHook hasFilter x.accepts) ↔
      h.globalHook = true ∨ hasFilter = false ∨ h.accepts = true := by
  simp [member,wfSelect]

theorem terminal_observer_skips_tool_dispatch : wfObserverSkips "tools/execute" = true := by decide

/-- Each listener invocation allocates its own called flag, even if two
    registered hooks have the same JS function. The ordinal identifies its next closure. -/
structure State where
  remaining : List String
  flags : List Bool
  deriving BEq

inductive Event | listener (label : String) | inner | repeated | absent deriving DecidableEq

def enter (s : State) : State × Event :=
  match s.remaining with
  | [] => (s,.inner)
  | cb::later => (⟨later,s.flags ++ [wfInitial]⟩,.listener cb)

theorem enter_inner_iff (s : State) :
    (enter s).2 = .inner ↔ wfAtInner (!s.remaining.isEmpty) = true := by
  cases h : s.remaining <;> simp [enter,h,wfAtInner]

inductive Use | missing | used | advance deriving DecidableEq

/-- Lookup a captured closure by allocation ordinal. A missing ordinal is
    an observation seam: nothing is invoked. On a valid first call the write
    is visible before any recursive dispatch or await. -/
def mark : Nat → List Bool → List Bool × Use
  | _,[] => ([],.missing)
  | 0,b::bs => if wfReject b then (b::bs,.used) else (wfMark::bs,.advance)
  | n+1,b::bs => let (tail,u) := mark n bs; (b::tail,u)

def invoke (s : State) (index : Nat) : State × Event :=
  let (flags,u) := mark index s.flags
  match u with
  | .missing => (s,.absent)
  | .used => (s,.repeated)
  | .advance => enter {s with flags}

def walk : State → List Nat → State × List Event
  | s,[] => (s,[])
  | s,n::ns =>
    let (s',ev) := invoke s n
    let (last,events) := walk s' ns
    (last,ev::events)

def run (hooks : List String) (attempts : List Nat) : State × List Event :=
  let (s,first) := enter ⟨hooks,[]⟩
  let (last,rest) := walk s attempts
  (last,first::rest)

def innerCount (events : List Event) := events.count .inner

private theorem mark_credit (n : Nat) (flags : List Bool) :
    (mark n flags).1.count false + (if (mark n flags).2 = .advance then 1 else 0) = flags.count false := by
  induction n generalizing flags with
  | zero => cases flags with
            | nil => rfl
            | cons b bs => cases b <;> simp [mark,wfReject,wfMark]
  | succ n ih =>
    cases flags with
    | nil => rfl
    | cons b bs =>
      have h := ih bs
      cases e : (mark n bs).2 <;> cases b <;> simp [mark,e] at h ⊢ <;> omega

private theorem enter_credit (s : State) :
    (enter s).1.flags.count false + (if (enter s).2 = .inner then 1 else 0) = s.flags.count false + 1 := by
  cases h : s.remaining <;> simp [enter,h,wfInitial]

private theorem invoke_credit (s : State) (n : Nat) :
    (invoke s n).1.flags.count false + (if (invoke s n).2 = .inner then 1 else 0) = s.flags.count false := by
  have count := mark_credit n s.flags
  cases use : (mark n s.flags).2 with
  | missing | used => simp [invoke,use]
  | advance =>
    simp [use] at count
    simpa [invoke,use,count] using enter_credit {s with flags := (mark n s.flags).1}

private theorem walk_credit (s : State) (xs : List Nat) :
    (walk s xs).1.flags.count false + innerCount (walk s xs).2 = s.flags.count false := by
  induction xs generalizing s with
  | nil => simp [walk,innerCount]
  | cons n xs ih =>
    have first := invoke_credit s n
    have later := ih (invoke s n).1
    simp only [walk,innerCount,List.count_cons]
    unfold innerCount at later
    cases ev : (invoke s n).2 <;> simp_all
    omega

/-- For a real waterfall invocation, there is exactly one unspent next
    remaining or exactly one invocation of the innermost continuation. -/
theorem closure_conservation (hooks : List String) (xs : List Nat) :
    (run hooks xs).1.flags.count false + innerCount (run hooks xs).2 = 1 := by
  have first := enter_credit ⟨hooks,[]⟩
  have later := walk_credit (enter ⟨hooks,[]⟩).1 xs
  simp only [run,innerCount,List.count_cons]
  unfold innerCount at later
  cases ev : (enter ⟨hooks,[]⟩).2 <;> simp_all

theorem inner_at_most_once (hooks : List String) (xs : List Nat) : innerCount (run hooks xs).2 ≤ 1 := by
  have h := closure_conservation hooks xs
  omega

structure Dispatch where
  prepared : String
  hasFilter : Bool
  hooks : List Hook
  attempts : List Nat
  abortedAtBody : Bool
  definitionFound : Bool

/-- One completed prepare at the scheduler startCall switch. Only a normal
    dispatch reaches the event bus. Each inner checks the signal and tool lookup. -/
def nativeCount (d : Dispatch) :=
  if wfDispatchArm d.prepared && Pure.dshNativeBody true d.abortedAtBody d.definitionFound then
    innerCount (run (selected d.hasFilter d.hooks) d.attempts).2
  else 0

theorem native_count_le_one (d : Dispatch) : nativeCount d ≤ 1 := by
  unfold nativeCount
  split
  · exact inner_at_most_once ..
  · decide

theorem native_entry_iff (d : Dispatch) : nativeCount d = 1 ↔
    d.prepared = "dispatch" ∧ d.abortedAtBody = false ∧ d.definitionFound = true ∧
    innerCount (run (selected d.hasFilter d.hooks) d.attempts).2 = 1 := by
  cases ha : d.abortedAtBody <;> cases hf : d.definitionFound <;> simp [nativeCount,wfDispatchArm,Pure.dshNativeBody,ha,hf]
  split <;> simp_all

/-- Timeout policy can call next after an ordinary lookup and, if configured,
    successful deadline construction. The checkpoint listener uses its existing
    flush/abort semantics. A suspended flush has not yet issued its next. -/
def timeoutNext (lookupOK hasBudget deadlineOK : Bool) :=
  lookupOK && (wfNoDeadline hasBudget || deadlineOK)

def bundled (kind : String) (timeoutFirst timeoutPass checkpointPass lateAbort found : Bool) : Dispatch :=
  let timeout : Hook := ⟨"timeout",false,true⟩
  let checkpoint : Hook := ⟨"checkpoint",false,true⟩
  let first := if timeoutFirst then timeoutPass else checkpointPass
  let second := if timeoutFirst then checkpointPass else timeoutPass
  let attempts := if first then (if second then [0,1] else [0]) else []
  ⟨kind,false,if timeoutFirst then [timeout,checkpoint] else [checkpoint,timeout],attempts,lateAbort,found⟩

theorem bundled_native_entry_iff (kind : String) (order timeoutPass checkpointPass lateAbort found : Bool) :
    nativeCount (bundled kind order timeoutPass checkpointPass lateAbort found) = 1 ↔
    kind = "dispatch" ∧ timeoutPass = true ∧ checkpointPass = true ∧ lateAbort = false ∧ found = true := by
  rw [native_entry_iff]
  cases order <;> cases timeoutPass <;> cases checkpointPass <;>
    simp [bundled,selected,wfSelect,run,enter,walk,invoke,mark,wfInitial,wfMark,wfReject,innerCount]

theorem top_level_bundled_entry_iff (kind : String) (order lookup budget deadline checkpointAbort lateAbort found : Bool)
    (flush : Checkpoint.Status) :
    nativeCount (bundled kind order (timeoutNext lookup budget deadline) (Checkpoint.toolNext true false checkpointAbort flush)
      lateAbort found) = 1 ↔ kind = "dispatch" ∧ lookup = true ∧ (budget = false ∨ deadline = true) ∧
        flush = .ok ∧ checkpointAbort = false ∧ lateAbort = false ∧ found = true := by
  rw [bundled_native_entry_iff]
  cases flush <;> simp [timeoutNext,wfNoDeadline,Checkpoint.toolNext,Pure.skipToolCheckpoint,and_assoc]

def bodies (ds : List (String × ApprovalLifetime.Entry α)) (plan : String → ApprovalLifetime.Entry α → Dispatch) :=
  ds.flatMap fun (key,e) => List.replicate (nativeCount (plan key e)) (key,e.epoch)

private theorem dispatches_sublist (ds : List (String × ApprovalLifetime.Entry α)) (plan : String → ApprovalLifetime.Entry α → Dispatch) :
    (bodies ds plan).Sublist (ds.map (fun (k,e) => (k,e.epoch))) := by
  induction ds with
  | nil => simp [bodies]
  | cons head rest ih =>
    obtain ⟨k,e⟩ := head
    have bound := native_count_le_one (plan k e)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bound with zero|one
    · simpa [bodies,zero] using ih.cons (k,e.epoch)
    · simpa [bodies,one] using ih.cons_cons (k,e.epoch)

/-- Each admitted registration contributes its actual native count through
    one batch preparation. Body entries may be observed in any scheduling order. -/
theorem native_approval_not_reused (xs : List (Action α)) (table : Table α)
    (plan : String → ApprovalLifetime.Entry α → Dispatch) (actual : List (String × Nat))
    (order : actual.Perm (bodies (history xs table) plan)) : actual.Nodup :=
  reordered_body_schedule_safe xs table _ actual (dispatches_sublist _ plan) order

end HarnessSecurity.Waterfall
