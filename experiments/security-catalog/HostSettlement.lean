import HostApproval
import «HostSettlementProgram.types»

namespace HarnessSecurity.HostSettlement
open HostApproval

/-- The optional fields distinguish failure before startup from failure of a
    named run. On success the public DSH response type requires the run ID. -/
inductive Reply where
  | success (id : String)
  | failure (reason : String) (id : Option String) (startedHere : Option Bool)
  deriving DecidableEq, Repr

def Reply.id : Reply → Option String
  | .success id => some id
  | .failure _ id _ => id

def Reply.ok : Reply → Bool
  | .success _ => true
  | .failure .. => false

structure Active extends Running where
  startedFor : Option String

abbrev Runs := String → Option Active

def accept (run : Option Active) (r : Reply) : Bool :=
  !Pure.hsWrongRun r.ok r.id.isSome (run.map (fun a => a.runId) != r.id)

inductive Change where
  | commit (pkg : String)
  | retract (runId : String)
  | keep
  deriving DecidableEq, Repr

/-- Changes to the committed package or active run. Refusals and failed
    loads can also update diagnostic and attempt fields outside this view. -/
def change (request : Option String) (run : Option Active) (r : Reply) : Change :=
  match run, r with
  | some a, .success id => if a.runId == id then .commit a.pkg else .keep
  | some a, .failure reason id started =>
    if reason != "rejected" &&
        Pure.hsRetract true (id == some a.runId) request.isNone (a.startedFor == request) (started != some false)
    then .retract a.runId else .keep
  | none, _ => .keep

/-- A receipt at the claim point, before waiting for settlement or publication. -/
structure Claim where
  ticket : Ticket
  effect : Change

def answer (key : String) (pending : Option Ticket) (runs : Runs) (r : Reply) : Option Claim := do
  let t ← pending
  let a := runs t.plugin
  guard (accept a r)
  return ⟨t,change (some key) a r⟩

theorem success_claim (key : String) (pending : Option Ticket) (runs : Runs) (id : String) (c : Claim) :
    answer key pending runs (.success id) = some c ↔
      ∃ t a, pending = some t ∧ runs t.plugin = some a ∧ a.runId = id ∧ c = ⟨t,.commit a.pkg⟩ := by
  cases pending with
  | none => simp [answer]
  | some t =>
    cases hr : runs t.plugin with
    | none => simp [answer,accept,Reply.id,Reply.ok,Pure.hsWrongRun,hr]
    | some a =>
      by_cases h : a.runId = id <;> simp [answer,accept,Reply.id,Reply.ok,Pure.hsWrongRun,hr,h,change]
      exact eq_comm

theorem failure_retraction (key : String) (a : Active) (reason : String) (id : Option String)
    (started : Option Bool) :
    change (some key) (some a) (.failure reason id started) = .retract a.runId ↔
      reason ≠ "rejected" ∧ id = some a.runId ∧ a.startedFor = some key ∧ started ≠ some false := by
  simp [change,Pure.hsRetract]

/-- Events use the ID returned by the pending lookup for cancellation. Project
    the real keyed map onto one observed ID. Other IDs preserve its slot. -/
inductive Op where
  | arm (t : Ticket)
  | cancel
  | reply (runs : Runs) (response : Reply)

structure Event where
  key : String
  op : Op

structure Step where
  pending : Option Ticket
  claimed : Bool

def step (key : String) (pending : Option Ticket) (e : Event) : Step :=
  if e.key != key then ⟨pending,false⟩ else
  match e.op with
  | .arm t => ⟨some t,false⟩
  | .cancel => ⟨none,false⟩
  | .reply runs r =>
    if (answer key pending runs r).isSome then ⟨none,true⟩ else ⟨pending,false⟩

def arms (key : String) (e : Event) : Nat :=
  match e.op with
  | .arm _ => (e.key == key).toNat
  | _ => 0

def claims (key : String) (pending : Option Ticket) : List Event → Nat
  | [] => 0
  | e :: es =>
    let next := step key pending e
    next.claimed.toNat + claims key next.pending es

private theorem capacity (key : String) (pending : Option Ticket) (e : Event) :
    let next := step key pending e
    next.claimed.toNat + next.pending.isSome.toNat ≤ pending.isSome.toNat + arms key e := by
  obtain ⟨k,op⟩ := e
  by_cases h : k = key
  · subst k
    cases op with
    | arm _ => simp [step,arms]
    | cancel => simp [step,arms]
    | reply runs r =>
      cases pending with
      | none => simp [step,arms,answer]
      | some t =>
        cases ha : answer key (some t) runs r <;> simp [step,arms,ha]
  · cases op <;> simp [step,arms,h]

/-- Arbitrary arrival order, cancellations, changes of active run and even
    explicit ID reuse. Each further successful claim needs another arm. -/
theorem claim_bound (key : String) (pending : Option Ticket) (events : List Event) :
    claims key pending events ≤ pending.isSome.toNat + (events.map (arms key)).sum := by
  induction events generalizing pending with
  | nil => simp [claims]
  | cons e es ih =>
    have h := capacity key pending e
    have tail := ih (step key pending e).pending
    simp only [claims,List.map_cons,List.sum_cons]
    dsimp only at h
    omega

theorem once_per_registration (key : String) (t : Ticket) (events : List Event)
    (noRearm : ∀ e ∈ events, arms key e = 0) : claims key (some t) events ≤ 1 := by
  have zero : (events.map (arms key)).sum = 0 := by
    induction events with
    | nil => rfl
    | cons e es ih =>
      simp only [List.map_cons,List.sum_cons,noRearm e (by simp),Nat.zero_add]
      exact ih (fun x hx => noRearm x (List.mem_cons_of_mem _ hx))
  simpa [zero] using claim_bound key (some t) events

/-- The claim precedes the await. A Host snapshot taken after it and before
    any re-registration cannot hand this request to the activation service. -/
theorem consumed_stops_handoff (s : Host) (c : Call) (gone : s.requests c.request = none) :
    host s c = none := by
  cases h : host s c with
  | none => rfl
  | some a =>
    obtain ⟨_,_,_,_,_,ticket, _⟩ := (host_iff ..).mp h
    simp [gone] at ticket

/-- If another allowed handoff still sees the exact installed run and package,
    the Host returns an attachment receipt and skips a fresh Host start. -/
theorem installed_retry_attaches (s : Host) (c : Call) (a : Activation) (current : Running)
    (allowed : host s c = some a) (atEntry : s.active c.plugin = some current.runId)
    (same : current.runId = a.runId) (hasHost failed : Bool) :
    startFresh a current.pkg (some current) hasHost failed = some ⟨⟨a.runId,current.pkg⟩,false⟩ := by
  obtain ⟨p,t,l,_,_,_,_,_,_,rfl⟩ := (host_iff ..).mp allowed
  change current.runId = l.runId at same
  simp [startFresh,handoff,Pure.haAttach,atEntry,same]

/-- Connect the earlier Web handoff to successful settlement. Both the ticket
    and installed run can change while the browser is loading the package. -/
theorem approved_commit (rows : String → Option BrowserRow) (busy : String → Bool)
    (key : String) (future : Bool) (s : Host) (handover : Activation)
    (approved : (page rows busy key future >>= host s) = some handover)
    (now : String → Option Ticket) (sameTicket : now key = s.requests key)
    (runs : Runs) (a : Active) (stillActive : runs handover.call.plugin = some a)
    (sameRun : a.runId = handover.runId) (samePackage : a.pkg = handover.call.pkg) :
    ∃ row c, rows key = some row ∧
      answer key (now key) runs (.success handover.runId) = some c ∧
      c.ticket.plugin = row.plugin ∧ c.ticket.runId = handover.runId ∧ c.effect = .commit row.pkg := by
  obtain ⟨row,p,t,hr,_,hc,_,_,_,ht,hplugin,_,_,hid,_,_⟩ := approval_binding rows busy key future s handover approved
  have lookup : runs t.plugin = some a := by simpa [hplugin,hc] using stillActive
  have pkg : a.pkg = row.pkg := by simpa [hc] using samePackage
  refine ⟨row,⟨t,.commit a.pkg⟩,hr,(success_claim ..).mpr ⟨t,a,sameTicket.trans ht,lookup,sameRun,rfl⟩,hplugin,hid.symm,?_⟩
  simp [pkg]

end HarnessSecurity.HostSettlement
