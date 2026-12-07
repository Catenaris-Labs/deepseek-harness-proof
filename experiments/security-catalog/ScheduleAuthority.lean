import ScheduleSource
import ExecutorEntry

namespace HarnessSecurity.ScheduleAuthority
open ScheduleSource

/-- The header depth has already passed session validation. For the runtime
    option, none denotes a failed JS safe-integer check. An absent option is 0. -/
structure Caller where
  session : String
  cwd : Option String
  preset : Option String
  headerDepth : Nat
  runtimeDepth : Option Nat
  deriving DecidableEq, Repr

def root (a : Caller) := a.runtimeDepth.any fun d => max a.headerDepth d == 0

inductive Choice | thisSession | newOnce | newSession deriving DecidableEq, Repr
inductive Target
  | session (id : String)
  | newSession (once : Bool) (cwd preset : Option String)
  deriving DecidableEq, Repr

def target (a : Caller) : Choice → Target
  | .thisSession => .session a.session
  | .newOnce => .newSession true a.cwd a.preset
  | .newSession => .newSession false a.cwd a.preset

structure Patch (α : Type) where
  title : Option String
  prompt : Option String
  rrule : Option String
  target : Option α
  active : Option Bool
  deriving DecidableEq, Repr

def Patch.empty (p : Patch α) :=
  p.title.isNone && p.prompt.isNone && p.rrule.isNone && p.target.isNone && p.active.isNone

def Patch.resolve (p : Patch Choice) (a : Caller) : Patch Target :=
  ⟨p.title,p.prompt,p.rrule,p.target.map (ScheduleAuthority.target a),p.active⟩

inductive Args
  | create (title prompt rrule : String) (choice : Choice)
  | list (active : Option Bool) (limit offset : Option Int)
  | view (id : String)
  | edit (id : String) (remove : Bool) (version : Option String) (patch : Patch Choice)
  deriving DecidableEq, Repr

def Args.operation : Args → Operation
  | .create .. => .create | .list .. => .list | .view .. => .view | .edit .. => .edit

inductive Request
  | create (title prompt rrule : String) (dest : Target) (actor signal : String)
  | list (active : Option Bool) (limit offset : Option Int)
  | view (id : String)
  | delete (id : String) (version : Option String) (actor signal : String)
  | update (id : String) (version : Option String) (patch : Patch Target) (actor signal : String)
  deriving DecidableEq, Repr, BEq

def service (a : Caller) (signal : String) : Args → Option Request
  | .create t m rr c => some (.create t m rr (target a c) a.session signal)
  | .list active limit offset => some (.list active limit offset)
  | .view id => some (.view id)
  | .edit id del v p =>
    if del then if p.empty then some (.delete id v a.session signal) else none
    else if p.empty then none else some (.update id v (p.resolve a) a.session signal)

/-- caller, signal and checked arguments are sampled from the same native
    execute frame. selected is the stock definition returned by the tool
    lookup; replacement definitions have no stock Schedule observation. -/
structure Frame where
  name : String
  signal : String
  selected : Option Operation
  caller : Option Caller
  args : Args

private def whenTrue (b : Bool) (result : Option α) : Option α := if b then result else none

private theorem whenTrue_iff (b : Bool) (o : Option α) (r : α) :
    whenTrue b o = some r ↔ b = true ∧ o = some r := by cases b <;> simp [whenTrue]

def afterEntry (f : Frame) : Option Request :=
  whenTrue (decide (f.selected = some f.args.operation) && f.name == toolName f.args.operation)
    (f.caller.bind fun a => whenTrue (root a) (service a f.signal f.args))

def dispatched (gate : String) (q : Approval.Question) (s : Approval.Stages) (f : Frame) :=
  whenTrue (Approval.admitsBody gate q s) (afterEntry f)

theorem request_iff (gate : String) (q : Approval.Question) (s : Approval.Stages) (f : Frame) (r : Request) :
    dispatched gate q s f = some r ↔
      (gate = "allow" ∨ gate = "ask" ∧ Approval.accepted q) ∧ Approval.runnable s ∧
      f.selected = some f.args.operation ∧ f.name = toolName f.args.operation ∧
      ∃ a, f.caller = some a ∧ a.runtimeDepth = some 0 ∧ a.headerDepth = 0 ∧ service a f.signal f.args = some r := by
  have root_iff (a : Caller) : root a = true ↔ a.runtimeDepth = some 0 ∧ a.headerDepth = 0 := by
    cases rd : a.runtimeDepth with
    | none => simp [root,rd]
    | some d => simp [root,rd]; omega
  simp only [dispatched,afterEntry,whenTrue_iff,Approval.tool_body_iff,Bool.and_eq_true,beq_iff_eq,
    Option.bind_eq_some_iff,decide_eq_true_eq,root_iff,and_assoc]

theorem denial_stops_service (gate : String) (q : Approval.Question) (s : Approval.Stages) (f : Frame)
    (deny : ¬ (gate = "allow" ∨ gate = "ask" ∧ Approval.accepted q)) :
    dispatched gate q s f = none := by
  cases h : dispatched gate q s f with
  | none => rfl
  | some r => exact False.elim (deny ((request_iff ..).mp h).1)

/-- Observe the scheduled slot and the selected definition at body entry.
    f.name is the actual name at lookup; a stable name across wrappers
    is a premise where the theorem connects it to the model's batch. -/
def fromBatch (preset : String) (actor scope native ptc : Nat) (calls : List ExecutorEntry.Call)
    (i : Nat) (gate : String) (q : Approval.Question) (s : Approval.Stages) (frame : Frame) : Option Request := do
  let _ ← ExecutorEntry.rootBody (ExecutorEntry.stock preset scope native ptc) [actor,scope] calls i gate q s
  afterEntry frame

theorem batch_origin (preset : String) (actor scope native ptc : Nat) (calls : List ExecutorEntry.Call)
    (i : Nat) (gate : String) (q : Approval.Question) (s : Approval.Stages) (f : Frame) (r : Request)
    (binding : ∀ c, calls[i]? = some c → c.name = f.name)
    (hit : fromBatch preset actor scope native ptc calls i gate q s f = some r) :
    (calls.map ExecutorEntry.Call.id).Nodup ∧ preset ≠ "ptc" ∧
    ∃ c, calls[i]? = some c ∧ c.name = toolName f.args.operation ∧ dispatched gate q s f = some r := by
  obtain ⟨inst,body,request⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨unique,kind,⟨c,pos,top⟩,auth,run⟩ := ExecutorEntry.stock_body_authorized _ _ _ _ _ _ _ _ _ _ _ body
  have entered := (Approval.tool_body_iff gate q s).mpr ⟨auth,run⟩
  have out : dispatched gate q s f = some r := by simpa [dispatched,whenTrue,entered] using request
  have name := (binding c pos).trans (((request_iff ..).mp out).2.2.2.1)
  refine ⟨unique,?_,c,pos,name,out⟩
  intro ptcPreset
  subst preset
  simp at kind
  subst inst
  have code : c.name = "run_code" := top.resolve_left (by simp)
  rw [name] at code
  exact (show ∀ op, toolName op ≠ "run_code" by intro op; cases op <;> decide) _ code

/-- PTC nested calls use their own prepare result and Schedule caller check.
    The PTC program's outer authorization is not an input here. -/
theorem ptc_request (gate : String) (q : Approval.Question) (s : Approval.Stages) (f : Frame) :
    whenTrue (ExecutorEntry.nestedBody gate q s) (afterEntry f) = dispatched gate q s f := by
  have same : ExecutorEntry.nestedBody gate q s = Approval.admitsBody gate q s := by
    have equiv := (ExecutorEntry.nested_body_iff gate q s).trans (Approval.tool_body_iff gate q s).symm
    cases h : ExecutorEntry.nestedBody gate q s <;> cases h' : Approval.admitsBody gate q s <;> try rfl
    all_goals simp_all
  rw [same]; rfl

theorem existing_target_iff (a : Caller) (choice : Choice) (id : String) :
    target a choice = .session id ↔ choice = .thisSession ∧ id = a.session := by
  cases choice <;> simp [target,eq_comm]

/-- An issued tasks.put/delete is observable even if its Promise later fails.
    current = none means no row; some none means a row with no revision.
    flags are host outcomes at the indicated points in the serialized edit. -/
structure Store where
  resolved : Bool
  opened : Bool
  cancelled : Bool
  current : Option (Option String)
  validated : Bool
  cancelledAfterValidation : Bool
  revised : Bool

inductive Mutation | put (id : String) | erase (id : String) deriving DecidableEq, Repr, BEq

def revisionMatches (wanted actual : Option String) := !conflict wanted.isSome (wanted != actual)

def checkTarget (p : Patch Target) := requiresTarget p.target.isSome p.rrule.isSome (p.active == some true)

def mutate (st : Store) (r : Request) : Option Mutation :=
  whenTrue (st.opened && !st.cancelled) (st.current.bind fun current =>
    match r with
    | .delete id wanted _ _ => whenTrue (revisionMatches wanted current) (some (.erase id))
    | .update id wanted p _ _ =>
      whenTrue ((!p.target.isSome || st.resolved) && revisionMatches wanted current &&
        (!checkTarget p || (st.validated && !st.cancelledAfterValidation)) && st.revised) (some (.put id))
    | _ => none)

/-- At the table call the key, action, and revision still belong to the edit
    from this frame. Normal revision/timing/schema construction and selected
    table are the host inputs before the put observation. -/
theorem edit_mutation (gate : String) (q : Approval.Question) (s : Approval.Stages) (f : Frame)
    (id : String) (del : Bool) (v : Option String) (p : Patch Choice) (st : Store) (m : Mutation)
    (args : f.args = .edit id del v p)
    (hit : (dispatched gate q s f).bind (mutate st) = some m) :
    (gate = "allow" ∨ gate = "ask" ∧ Approval.accepted q) ∧ Approval.runnable s ∧
    f.selected = some .edit ∧ f.name = toolName .edit ∧
    ∃ a rev, f.caller = some a ∧ a.runtimeDepth = some 0 ∧ a.headerDepth = 0 ∧
      st.current = some rev ∧ (v = none ∨ v = rev) ∧
      ((del = true ∧ p.empty = true ∧ m = .erase id) ∨
       (del = false ∧ p.empty = false ∧ m = .put id ∧
        (checkTarget (p.resolve a) = true → st.validated = true ∧ st.cancelledAfterValidation = false))) := by
  obtain ⟨r,req,change⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨auth,run,selected,name,a,caller,depth,header,serviceHit⟩ := (request_iff ..).mp req
  rw [args] at selected name serviceHit
  obtain ⟨_,rowHit⟩ := (whenTrue_iff ..).mp change
  obtain ⟨rev,row,storage⟩ := Option.bind_eq_some_iff.mp rowHit
  refine ⟨auth,run,selected,name,a,rev,caller,depth,header,row,?_⟩
  cases del <;> cases empty : p.empty <;> simp [service,empty] at serviceHit
  all_goals subst r
  all_goals simp [whenTrue_iff,revisionMatches,conflict] at storage
  all_goals simp_all [revisionMatches,conflict] <;> grind

end HarnessSecurity.ScheduleAuthority
