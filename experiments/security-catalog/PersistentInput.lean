import PersistentInputSource
import TerminalAccess

namespace HarnessSecurity.PersistentInput
open PersistentInputSource TerminalAccess

/-- Observations taken after the asynchronous foreground inspection. -/
structure Late where
  inspected : Bool
  sameOperation : Bool
  closing : Bool
  interruptingThis : Bool
  cancelRequested : Bool

def wrapped (windows : Bool) := if windows then wrapPwsh else wrapBash

/-- The first send submits the wrapper. Later polling sends no text and no CR. -/
def bytes (windows : Bool) (cmd startMark endMark : String) (first : Bool) (late : Late) : Option String :=
  let text := input (if first then wrapped windows cmd startMark endMark else "") first
  if late.inspected && late.sameOperation && !late.closing && !late.interruptingThis &&
      !text.isEmpty && !late.cancelRequested then some text else none

theorem provider_bytes (win : Bool) (cmd a b : String) (first : Bool) (late : Late) (value : String) :
    bytes win cmd a b first late = some value ↔ first = true ∧
      late.inspected = true ∧ late.sameOperation = true ∧ late.closing = false ∧
      late.interruptingThis = false ∧ late.cancelRequested = false ∧
      value = wrapped win cmd a b ++ "\r" := by
  have nonempty : (wrapped win cmd a b ++ "\r").isEmpty = false := by simp
  cases first <;> simp [bytes, input, nonempty, eq_comm (a := value), and_assoc]

structure Frame where
  /-- The captured exec.agent reference, registry result and args of this slot. -/
  owner : Option Nat
  stock : Bool
  nonblank : Bool
  dequeuedLive : Bool
  command : String
  startMark : String
  endMark : String
  /-- Session ID returned by the owner-keyed shell cache or spawn. -/
  sessionId : String
  requestRef : Nat
  /-- Normal completion from startSend through entry into beginSend. -/
  localStarted : Bool
  first : Bool
  late : Late

structure Write where
  terminal : Nat
  text : String
  deriving DecidableEq

def allowedSend (win : Bool) (slot : ExecutorEntry.Call) (f : Frame)
    (table : String → Option Record) (terminalOf : Nat → Nat) : Option Write := do
  guard (slot.name == (if win then "pwsh" else "bash") && f.stock && f.nonblank && f.dequeuedLive)
  let owner ← f.owner
  let target ← issue table owner f.sessionId .startSend f.requestRef
  guard f.localStarted
  let text ← bytes win f.command f.startMark f.endMark f.first f.late
  return ⟨terminalOf target.backend,text⟩

theorem owned_write (win : Bool) (slot : ExecutorEntry.Call) (f : Frame)
    (table : String → Option Record) (terminalOf : Nat → Nat) (w : Write)
    (sent : allowedSend win slot f table terminalOf = some w) :
    slot.name = (if win then "pwsh" else "bash") ∧ f.stock = true ∧ f.nonblank = true ∧
    f.dequeuedLive = true ∧ f.localStarted = true ∧
    ∃ owner r, f.owner = some owner ∧ table f.sessionId = some r ∧ r.owner = owner ∧
      r.closing = false ∧ r.active = false ∧ f.first = true ∧ f.late.sameOperation = true ∧
      w = ⟨terminalOf r.backend, wrapped win f.command f.startMark f.endMark ++ "\r"⟩ := by
  obtain ⟨_,g,rest⟩ := Option.bind_eq_some_iff.mp sent
  obtain ⟨owner,caller,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨target,send,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,started,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨text,payload,eq⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨r,slotHit,ownerEq,guards,targetEq⟩ := (issued_iff ..).mp send
  obtain ⟨openSession,idle⟩ := (send_exclusive _).mp guards
  obtain ⟨first,_,same,_,_,_,bound⟩ := (provider_bytes ..).mp payload
  have gates : slot.name = (if win then "pwsh" else "bash") ∧ f.stock = true ∧ f.nonblank = true ∧
      f.dequeuedLive = true := by simpa [guard,and_assoc] using g
  have live : f.localStarted = true := by simpa [guard] using started
  exact ⟨gates.1,gates.2.1,gates.2.2.1,gates.2.2.2,live,owner,r,caller,slotHit,ownerEq,openSession,idle,
    first,same,by simpa [targetEq,bound] using (Option.some.inj eq).symm⟩

def fromModel (win : Bool) (actor scope native ptc : Nat) (calls : List ExecutorEntry.Call) (i : Nat)
    (gate : String) (q : Approval.Question) (st : Approval.Stages) (frame : ExecutorEntry.Call → Frame)
    (table : String → Option Record) (terminalOf : Nat → Nat) := do
  let _ ← ExecutorEntry.rootBody (ExecutorEntry.stock "minimal" scope native ptc) [actor,scope] calls i gate q st
  let slot ← calls[i]?
  allowedSend win slot {frame slot with owner := some actor} table terminalOf

theorem authorized_slot_write (win : Bool) (actor scope native ptc : Nat) (calls : List ExecutorEntry.Call) (i : Nat)
    (gate : String) (q : Approval.Question) (st : Approval.Stages) (frame : ExecutorEntry.Call → Frame)
    (table : String → Option Record) (terminalOf : Nat → Nat) (w : Write)
    (sent : fromModel win actor scope native ptc calls i gate q st frame table terminalOf = some w) :
    (calls.map ExecutorEntry.Call.id).Nodup ∧
    (gate = "allow" ∨ gate = "ask" ∧ Approval.accepted q) ∧ Approval.runnable st ∧
    ∃ slot r, calls[i]? = some slot ∧ slot.name = (if win then "pwsh" else "bash") ∧
      table (frame slot).sessionId = some r ∧ r.owner = actor ∧
      w = ⟨terminalOf r.backend, wrapped win (frame slot).command (frame slot).startMark (frame slot).endMark ++ "\r"⟩ := by
  obtain ⟨inst,entry,rest⟩ := Option.bind_eq_some_iff.mp sent
  obtain ⟨slot,pos,request⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨ids,_,_,policy,canRun⟩ := (ExecutorEntry.public_body_iff ..).mp entry
  obtain ⟨name,_,_,_,_,owner,r,caller,record,owned,_,_,_,_,dest⟩ := owned_write _ _ _ _ _ _ request
  have same : actor = owner := Option.some.inj caller
  exact ⟨ids,policy,canRun,slot,r,pos,name,record,owned.trans same.symm,dest⟩

end HarnessSecurity.PersistentInput
