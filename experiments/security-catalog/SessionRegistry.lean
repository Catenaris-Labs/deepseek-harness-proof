import ColdRestore

namespace HarnessSecurity.SessionRegistry
open Lean

/-- Tokens distinguish JS object identity from the public session ID. -/
structure Session where
  objId : Nat
  id : String
  events : List Json
  deriving Inhabited

structure Entry where
  token : Nat
  session : Session
  phase : String
  deriving Inhabited

structure Registry where
  slot : String → Option Entry
  attachment : Nat → Option Entry

private def put [DecidableEq α] (f : α → β) (k : α) (v : β) (atKey : α) :=
  if atKey = k then v else f atKey

def enter (r : Registry) (s : Session) (fresh : Nat) : Option Registry :=
  if Pure.registryOccupied (r.slot s.id).isSome (r.attachment s.objId).isSome then none else
    let e : Entry := ⟨fresh,s,"pending"⟩
    some ⟨put r.slot s.id (some e),put r.attachment s.objId (some e)⟩

/-- Argument delivered when a synchronous session/created listener is invoked.
The pending guard is evaluated at announce entry. The implementation sets
dispatching before it invokes callbacks. Enumeration and invocation of the
listener are external conditions. -/
def creationArg (r : Registry) (s : Session) : Option Session := do
  let e ← r.attachment s.objId
  let same := (r.slot e.session.id).any fun actual => actual.token == e.token
  if Pure.registryReject false same || Pure.registryAnnounced e.phase then none else some s

def detach (r : Registry) (e : Entry) : Registry :=
  if Pure.registryStale ((r.slot e.session.id).any fun actual => actual.token == e.token) then r else
    ⟨put r.slot e.session.id none, put r.attachment e.session.objId none⟩

theorem occupied_stops_entry (r : Registry) (s : Session) (fresh : Nat) :
    (enter r s fresh).isNone = true ↔ (r.slot s.id).isSome ∨ (r.attachment s.objId).isSome := by
  cases a : r.slot s.id <;> cases b : r.attachment s.objId <;> simp [enter,Pure.registryOccupied,a,b]

theorem entered_target (r r' : Registry) (s : Session) (fresh : Nat) (ok : enter r s fresh = some r') :
    creationArg r' s = some s ∧
      (∀ k, k ≠ s.id → r'.slot k = r.slot k) ∧
      (∀ obj, obj ≠ s.objId → r'.attachment obj = r.attachment obj) := by
  unfold enter at ok
  split at ok
  · contradiction
  · cases ok
    simp [creationArg,put,Pure.registryReject,Pure.registryAnnounced]
    grind

theorem listener_requires_live_entry (r : Registry) (s arg : Session) (ok : creationArg r s = some arg) :
    ∃ e active, r.attachment s.objId = some e ∧ r.slot e.session.id = some active ∧
      active.token = e.token ∧ e.phase = "pending" ∧ arg = s := by
  cases ha : r.attachment s.objId with
  | none => simp [creationArg,ha] at ok
  | some e =>
    cases hr : r.slot e.session.id with
    | none => simp [creationArg,ha,hr,Pure.registryReject] at ok
    | some active =>
      by_cases same : active.token = e.token <;> by_cases pending : e.phase = "pending" <;>
        simp [creationArg,ha,hr,Pure.registryReject,Pure.registryAnnounced,same,pending] at ok
      exact ⟨e,active,rfl,hr,same,pending,ok.symm⟩

theorem stale_detach (r : Registry) (e active : Entry) (slot : r.slot e.session.id = some active)
    (different : active.token ≠ e.token) : detach r e = r := by
  simp [detach,slot,different,Pure.registryStale]

/-- The successful prior suffix flush, identity-preserving call into initializeAgent,
entry and synchronous delivery are the boundaries of this observation. -/
def resumeArg (r : Registry) (sid : String) (src : ColdRestore.Source) (clock : Json)
    (obj fresh : Nat) (sincePrepare : List Json) (flushed live invoked : Bool) : Option Session := do
  let history ← (ColdRestore.cold sid src clock).prepared
  if !(flushed && live && invoked) then none else
    let s : Session := ⟨obj,sid,history ++ sincePrepare⟩
    let installed ← enter r s fresh
    creationArg installed s

/-- An observer receiving a resumed session can rely on the validated disk metadata. -/
theorem resume_delivered_valid_header (r : Registry) (sid : String) (src : ColdRestore.Source) (clock : Json)
    (obj fresh : Nat) (sincePrepare : List Json) (flushed live invoked : Bool) (s : Session)
    (delivered : resumeArg r sid src clock obj fresh sincePrepare flushed live invoked = some s) :
    RestoreHeader.Valid sid src.diskHeader := by
  cases h : (ColdRestore.cold sid src clock).prepared with
  | none => simp [resumeArg,h] at delivered
  | some es => exact ColdRestore.restored_disk_header _ _ _ _ h

theorem resume_delivered_history (r : Registry) (sid : String) (src : ColdRestore.Source) (clock : Json)
    (obj fresh : Nat) (sincePrepare : List Json) (flushed live invoked : Bool) (s : Session)
    (delivered : resumeArg r sid src clock obj fresh sincePrepare flushed live invoked = some s) :
    s.id = sid ∧ s.objId = obj ∧ src.diskHeader.id = .text sid ∧
      s.events = src.persisted ++ (ColdRestore.cold sid src clock).repairAppend ++
        (ColdRestore.cold sid src clock).suffixAppend ++ sincePrepare := by
  unfold resumeArg at delivered
  cases h : (ColdRestore.cold sid src clock).prepared with
  | none => simp [h] at delivered
  | some es =>
    cases flushed <;> cases live <;> cases invoked <;> simp [h] at delivered
    cases en : enter r ⟨obj,sid,es ++ sincePrepare⟩ fresh with
    | none => simp [en] at delivered
    | some registry =>
      have created := (entered_target _ _ _ _ en).1
      simp [en,created] at delivered
      subst s
      obtain ⟨disk,_,history⟩ := ColdRestore.restored_history _ _ _ _ h
      exact ⟨rfl,rfl,disk,by rw [history]⟩

end HarnessSecurity.SessionRegistry
