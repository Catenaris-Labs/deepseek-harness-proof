import RestrictionOwner
import RollbackOrder
import «RollbackProgram.def»

namespace HarnessSecurity.SetupRollback

open RestrictionHistory

abbrev Binding := RestrictionHistory.Binding

/-- Restriction events from the synchronously executed listener prefix.
    The next position stays fixed across the two executions being compared. -/
def replay : Nat → List Binding → List Event → List Binding
  | _, live, [] => live
  | n, live, e::es => replay (n+1) (step n live e) es

def eraseToken (token : Nat) (xs : List Binding) := xs.filter (fun b => b.token != token)

private theorem erase_step (n token : Nat) (different : n ≠ token) (live : List Binding) (e : Event) :
    eraseToken token (step n live e) = step n (eraseToken token live) e := by
  unfold eraseToken step
  rw [List.filter_append,List.filter_filter,List.filter_filter]
  have extra : ((added n e).toList.filter fun b => b.token != token) = (added n e).toList := by
    cases he : added n e with
    | none => rfl
    | some b =>
      obtain ⟨_,_,_,eq,_,_⟩ := append_evidence _ _ _ he
      simp [eq,different]
  simp [extra,Bool.and_comm]

theorem erase_replay (token start : Nat) (older : token < start) (live : List Binding) (events : List Event) :
    eraseToken token (replay start live events) = replay start (eraseToken token live) events := by
  induction events generalizing start live with
  | nil => rfl
  | cons e rest ih =>
    simp only [replay]
    rw [ih (start+1) (by omega),erase_step start token (by omega)]

theorem older_binding (history : List Event) (b : Binding) (mem : b ∈ active history) : b.token < history.length := by
  obtain ⟨later,e,earlier,eq,added,_⟩ := (binding_origin history b).mp mem
  obtain ⟨_,_,_,pos,_,_⟩ := append_evidence _ _ _ added
  simp [pos,eq]; omega

/-- An installed restriction and its rollback can be erased as a pair.
    All independent callback edits persist, including identical masks. -/
theorem cancel_install (history later : List Event) (scope : Nat) (f : ToolScope.Filter) :
    eraseToken history.length (replay (history.length+1) (active history ++ [⟨history.length,scope,f⟩]) later)
      = replay (history.length+1) (active history) later := by
  rw [erase_replay _ _ (by omega)]
  have prior : eraseToken history.length (active history) = active history := by
    apply List.filter_eq_self.mpr
    intro b mem
    have lt := older_binding history b mem
    simp [Nat.ne_of_lt lt]
  have cancel : eraseToken history.length (active history ++ [⟨history.length,scope,f⟩]) =
      eraseToken history.length (active history) := by simp [eraseToken]
  rw [cancel,prior]

inductive Site | installing | removing deriving DecidableEq, Repr, BEq

structure Notice where
  edits : List Event := []
  unload : Bool := false
  throws : Bool := false
  deriving Repr

structure Frame where
  live : List Binding
  next : Nat
  armed : Bool := false
  owned : Bool := true
  captured : Bool := false
  undos : Nat := 0
  pruned : Option Bool := none
  seen : List (Site × List Binding) := []
  fault : Option Site := none

structure Target where
  id : Nat
  scope : Nat
  mask : ToolScope.Filter
  otherLocalEntries : Bool

def act (t : Target) (site : Site) (notice : Notice) (s : Frame) : RollbackOrder.Op → Frame
  | .append => {s with live := s.live ++ [⟨t.id,t.scope,t.mask⟩],next := s.next+1}
  | .arm => {s with armed := true}
  | .undo => if s.armed then
      {s with live := eraseToken t.id s.live, next := s.next+1, armed := false, undos := s.undos+1}
    else s
  | .prune => {s with pruned := some (Pure.rollbackPrunes true
      (Pure.rollbackEmpty (!t.otherLocalEntries) (!(s.live.any (fun b => b.scope == t.scope)))))}
  | .notify =>
    {s with
      live := replay s.next s.live notice.edits, next := s.next+notice.edits.length
      seen := s.seen ++ [(site,s.live)], fault := if notice.throws then some site else none,
      owned := s.owned && !notice.unload, captured := s.captured || (s.owned && notice.unload)}

def cleanup (t : Target) (notice : Notice) (s : Frame) :=
  let out := RollbackOrder.rollback.foldl (act t .removing notice) {s with fault := none}
  {out with owned := false}

def install (t : Target) (start stop : Notice) (s : Frame) :=
  let added := RollbackOrder.install.foldl (act t .installing start) s
  if added.fault.isSome then
    let out := cleanup t stop added
    {out with fault := out.fault.orElse (fun _ => added.fault)}
  else added

/-- A no-dependent Fiber unload clears synchronously but invokes the captured
    wrapper in a Promise job. Failed synchronous setup has already run undo. -/
def drain (t : Target) (stop : Notice) (s : Frame) :=
  if s.captured && s.armed then cleanup t stop s else s

def target (history : List Event) (scope : Nat) (mask : ToolScope.Filter) (other : Bool) : Target :=
  ⟨history.length,scope,mask,other⟩

def initial (history : List Event) : Frame := ⟨active history,history.length,false,true,false,0,none,[],none⟩

/-- Compared with the same two listener prefixes and no target mask, a
    synchronous setup error changes no surviving rule or rule order. -/
theorem failed_setup (history : List Event) (scope : Nat) (f : ToolScope.Filter) (other : Bool)
    (start stop : Notice) (failed : start.throws = true) :
    let t := target history scope f other
    let out := install t start stop (initial history)
    out.live = replay (history.length+1+start.edits.length+1)
      (replay (history.length+1) (active history) start.edits) stop.edits ∧
    out.undos = 1 ∧ out.armed = false ∧ out.owned = false ∧
    out.fault = some (if stop.throws then .removing else .installing) ∧ drain t stop out = out := by
  cases endError : stop.throws <;>
    simp [install,initial,target,cleanup,RollbackOrder.install,RollbackOrder.rollback,
      act,failed,endError,drain,cancel_install]

/-- The listener can synchronously observe the restriction before its undo
    was run. Successful setup with a captured wrapper retains it until drain. -/
theorem success_window (history : List Event) (scope : Nat) (f : ToolScope.Filter) (other : Bool)
    (start stop : Notice) (ok : start.throws = false) :
    let t := target history scope f other
    let visible := active history ++ [⟨history.length,scope,f⟩]
    let out := install t start stop (initial history)
    out.seen = [(.installing,visible)] ∧ out.live = replay (history.length+1) visible start.edits ∧
      out.armed = true ∧ out.undos = 0 ∧ out.captured = start.unload ∧ out.owned = !start.unload := by
  simp [install,initial,target,RollbackOrder.install,act,ok]

theorem captured_success (history : List Event) (scope : Nat) (f : ToolScope.Filter) (other : Bool)
    (start stop : Notice) (ok : start.throws = false) (captured : start.unload = true) :
    let t := target history scope f other
    let final := drain t stop (install t start stop (initial history))
    final.live = replay (history.length+1+start.edits.length+1)
      (replay (history.length+1) (active history) start.edits) stop.edits ∧
    final.undos = 1 ∧ final.owned = false ∧ final.armed = false := by
  simp [install,initial,target,cleanup,RollbackOrder.install,RollbackOrder.rollback,act,
    ok,captured,drain,cancel_install]

end HarnessSecurity.SetupRollback
