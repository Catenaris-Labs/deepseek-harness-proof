import PtyLaunch

namespace HarnessSecurity.PtyAllocation
open PtyLaunch PtyLaunchSource

structure Scope where
  unit : String
  literalArgv : List String
  runner : List String
  launcherCwd : String
  deriving DecidableEq, Repr

structure Allocation where
  file : String
  args : List String
  cwd : String
  savedCwd : Option String
  deriving DecidableEq, Repr

/-- Allocation at the node-pty call, with the preceding private request
    directory field when using Linux scope. Probe, environment construction
    and temporary-file setup must have reached the allocation expression. -/
def allocate (r : Request) (scope : Option Scope) (ready : Bool) : Option Allocation := do
  let file ← r.argv.head?
  guard (!file.isEmpty && ready)
  match scope with
  | none => return ⟨file,r.argv.drop 1,r.cwd,none⟩
  | some s => return ⟨systemd,scopeArgs s.unit s.literalArgv s.runner r.argv,s.launcherCwd,some r.cwd⟩

def finalCall (win : Bool) (actor ctx native ptc : Nat) (calls : List ExecutorEntry.Call) (i : Nat)
    (gate : String) (q : Approval.Question) (st : Approval.Stages)
    (f : ExecutorEntry.Call → Frame) (h : Host) (scope : Option Scope) (ready : Bool) :=
  (fromModel win actor ctx native ptc calls i gate q st f h).bind fun r => allocate r scope ready

def matchesRequest (r : Request) (scope : Option Scope) (a : Allocation) (file : String) (tail : List String) : Prop :=
  match scope with
    | none => a = ⟨file,tail,r.cwd,none⟩
    | some s => a = ⟨"systemd-run",["--user","--scope","--quiet","--collect"] ++ s.literalArgv ++
        ["--unit=" ++ s.unit,"--"] ++ s.runner ++ ["--"] ++ file :: tail,s.launcherCwd,some r.cwd⟩

theorem native_arguments (r : Request) (scope : Option Scope) (ready : Bool) (a : Allocation)
    (sent : allocate r scope ready = some a) :
    ready = true ∧ ∃ file tail, r.argv = file :: tail ∧ file ≠ "" ∧
      matchesRequest r scope a file tail := by
  cases arr : r.argv with
  | nil => simp [allocate,arr] at sent
  | cons file tail =>
    cases good : ready <;> by_cases empty : file = "" <;>
      simp [allocate,arr,good,empty] at sent
    refine ⟨rfl,file,tail,rfl,empty,?_⟩
    cases scope <;> simpa [matchesRequest,scopeArgs,systemd,List.append_assoc] using sent.symm

theorem slot_allocation (win : Bool) (actor ctx native ptc : Nat) (calls : List ExecutorEntry.Call) (i : Nat)
    (gate : String) (q : Approval.Question) (st : Approval.Stages)
    (f : ExecutorEntry.Call → Frame) (h : Host) (scope : Option Scope) (ready : Bool) (a : Allocation)
    (sent : finalCall win actor ctx native ptc calls i gate q st f h scope ready = some a) :
    (gate = "allow" ∨ gate = "ask" ∧ Approval.accepted q) ∧ Approval.runnable st ∧
    ∃ slot r, calls[i]? = some slot ∧ slot.name = (if win then "pwsh" else "bash") ∧
      resource h actor (f slot) r ∧ allocate r scope ready = some a := by
  obtain ⟨r,request,allocated⟩ := Option.bind_eq_some_iff.mp sent
  obtain ⟨_,policy,allowed,slot,found,name,authority⟩ := slot_resource _ _ _ _ _ _ _ _ _ _ _ _ _ request
  exact ⟨policy,allowed,slot,r,found,name,authority,allocated⟩

end HarnessSecurity.PtyAllocation
