import ApprovalBinding
import «ApprovalLifetimeProgram.types»

namespace HarnessSecurity.ApprovalLifetime
open Approval ApprovalBinding Replies

/-- The table is observed one event ID at a time. Epoch counts successful
    insertions for that key and labels JS pending-object lifetimes in the proof. -/
structure Ticket (α : Type) where
  capture : Capture α
  question : Question
  stages : Stages
  clients : List Nat

structure State (α : Type) where
  epoch : Nat
  pending : Option (Ticket α)

inductive Action (α : Type)
  | register (selected : String) (ticket : Ticket α)
  | deliver (eventId : String) (client : Nat)
  | disconnect (client : Nat)
  | cancel (eventId : String) (objectEpoch : Nat)
  | reply (wire : Wire) (answer : Answer)

structure Entry (α : Type) where
  epoch : Nat
  capture : Capture α

/-- A register input denotes successful UUID selection and context setup.
    The pre-existing pending entry excludes that UUID from selection. For
    replies, the existing decoder/peer/stream checks feed the native ask gate.
    A normal delegated body entry is observed even if the tool later fails. -/
def transition (id : String) (s : State α) (act : Action α) : State α × Option (Entry α) :=
  match act with
  | .register key t =>
    if id = key && !Pure.lifetimeOccupied s.pending.isSome then (⟨s.epoch+1,some t⟩,none) else (s,none)
  | .deliver key c =>
    if id = key then
      (⟨s.epoch,s.pending.map (fun t => {t with clients := if t.clients.contains c then t.clients else t.clients ++ [c]})⟩,none)
    else (s,none)
  | .disconnect c =>
    (⟨s.epoch,s.pending.map fun t => {t with clients := t.clients.filter (· != c)}⟩,none)
  | .cancel key generation =>
    if id = key && !Pure.lifetimeIgnoreCancel s.epoch generation then (⟨s.epoch,none⟩,none) else (s,none)
  | .reply w a =>
    match s.pending with
    | none => (s,none)
    | some t =>
      let next := step id (some t.clients) w a
      (⟨s.epoch,next.1.map (fun cs => {t with clients := cs})⟩,
        (bodyOn t.capture t.question t.stages next.2).map fun c => ⟨s.epoch,c⟩)

def entries (id : String) : List (Action α) → State α → List (Entry α)
  | [], _ => []
  | act::xs,s =>
    let (s',out) := transition id s act
    out.toList ++ entries id xs s'

def finalState (id : String) : List (Action α) → State α → State α
  | [],s => s
  | act::xs,s => finalState id xs (transition id s act).1

theorem entry_iff (id : String) (s : State α) (act : Action α) (e : Entry α) :
    (transition id s act).2 = some e ↔ ∃ t w a, act = .reply w a ∧ s.pending = some t ∧
      w.aborted = false ∧ w.interactions = "answer" ∧ w.kind = "owner" ∧
      w.streamOwner = some w.peer ∧ id = w.eventId ∧ w.client ∈ t.clients ∧ a = .result "allowed-once" ∧
      accepted {t.question with raw := "allowed-once"} ∧ runnable t.stages ∧ e = ⟨s.epoch,t.capture⟩ := by
  cases act with
  | register k t => simp [transition]; split <;> simp
  | cancel k n => simp [transition]; split <;> simp
  | deliver k c => simp [transition]; split <;> simp
  | disconnect c => simp [transition]
  | reply w a =>
    cases hp : s.pending with
    | none => simp [transition,hp]
    | some t =>
      simp only [transition,hp]
      change (Option.map _ (body t.capture t.question t.stages id (some t.clients) w a) = some e) ↔ _
      simp [routed_body_iff,and_assoc,eq_comm (a := e)]
      tauto

private theorem consumes (id : String) (cs : List Nat) (w : Wire) (a : Answer) (v : String)
    (hit : (step id (some cs) w a).2 = some (.result v)) :
    (step id (some cs) w a).1 = none := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := (accepted_value_iff ..).mp hit
  by_cases ok : allowed w && id == w.eventId && !Pure.dshIgnoreReply true (cs.contains w.client)
  · simp only [step,ite_eq_left ok]
  · simp only [step,ite_eq_right ok,reduceCtorEq] at hit

/-- First epoch still eligible to appear in the future body trace. -/
def floorEpoch (s : State α) := if s.pending.isSome then s.epoch else s.epoch+1

private theorem bounds (id : String) (s : State α) (act : Action α) :
    floorEpoch s ≤ floorEpoch (transition id s act).1 ∧
    ∀ e, (transition id s act).2 = some e →
      floorEpoch s ≤ e.epoch ∧ e.epoch < floorEpoch (transition id s act).1 := by
  cases s with
  | mk n p =>
    cases act with
    | register k t =>
      cases p <;> by_cases h : id = k <;> simp [transition,floorEpoch,h,Pure.lifetimeOccupied]
    | cancel k m =>
      cases p <;> by_cases h : id = k ∧ n = m <;> simp [transition,floorEpoch,Pure.lifetimeIgnoreCancel,h]
    | disconnect c => cases p <;> simp [transition,floorEpoch]
    | deliver k c => cases p <;> by_cases h : id = k <;> simp [transition,floorEpoch,h]
    | reply w a =>
      cases p with
      | none => simp [transition,floorEpoch]
      | some t =>
        constructor
        · cases h : (step id (some t.clients) w a).1 <;> simp [transition,h,floorEpoch]
        · intro e emitted
          obtain ⟨ticket,w',a',ha,ht,ab,inter,owner,peer,eid,cm,ans,_,_,eq⟩ := (entry_iff ..).mp emitted
          cases ha; cases ht; subst e
          have hit := (accepted_value_iff id "allowed-once" (some t.clients) w a).2
            ⟨ab,inter,owner,peer,eid,⟨_,rfl,cm⟩,ans⟩
          have closed := consumes _ _ _ _ _ hit
          simp [transition,closed,floorEpoch]

private theorem future_bound (id : String) (xs : List (Action α)) (s : State α) :
    ∀ e ∈ entries id xs s, floorEpoch s ≤ e.epoch := by
  induction xs generalizing s with
  | nil => simp [entries]
  | cons a xs ih =>
    intro e mem
    simp only [entries,List.mem_append,Option.mem_toList] at mem
    rcases mem with first|later
    · exact ((bounds id s a).2 e first).1
    · exact (bounds id s a).1.trans (ih _ e later)

theorem distinct_registrations_per_body (id : String) (xs : List (Action α)) (s : State α) :
    (entries id xs s).Pairwise (fun a b => a.epoch < b.epoch) := by
  induction xs generalizing s with
  | nil => simp [entries]
  | cons a xs ih =>
    cases he : (transition id s a).2 with
    | none => simpa [entries,he] using ih (transition id s a).1
    | some e =>
      simp only [entries,he,Option.toList_some,List.cons_append,List.nil_append,List.pairwise_cons]
      exact ⟨fun f mem => lt_of_lt_of_le ((bounds id s a).2 e he).2 (future_bound id xs _ f mem),ih _⟩

private theorem length_budget (id : String) (xs : List (Action α)) (s : State α) :
    (entries id xs s).length + floorEpoch s ≤ floorEpoch (finalState id xs s) := by
  induction xs generalizing s with
  | nil => simp [entries,finalState]
  | cons act xs ih =>
    have later := ih (transition id s act).1
    have ⟨mono,emitted⟩ := bounds id s act
    cases he : (transition id s act).2 with
    | none => simp [entries,he,finalState]; omega
    | some e =>
      have ⟨lower,upper⟩ := emitted e he
      simp [entries,he,finalState]
      omega

def registrations (id : String) : List (Action α) → State α → Nat
  | [],_ => 0
  | act::xs,s =>
    let added := match act with
      | .register key _ => if id = key && !Pure.lifetimeOccupied s.pending.isSome then 1 else 0
      | _ => 0
    added + registrations id xs (transition id s act).1

theorem epoch_counts_installations (id : String) (xs : List (Action α)) (s : State α) :
    (finalState id xs s).epoch = s.epoch + registrations id xs s := by
  induction xs generalizing s with
  | nil => simp [finalState,registrations]
  | cons act xs ih =>
    simp only [finalState,ih,registrations]
    cases act <;> simp only [transition] <;> first | (split <;> simp_all [Nat.add_assoc]) | simp

theorem retries_bounded_by_registrations (id : String) (xs : List (Action α)) :
    (entries id xs ⟨0,none⟩).length ≤ registrations id xs ⟨0,none⟩ := by
  have bound := length_budget id xs ⟨0,none⟩
  have count := epoch_counts_installations id xs ⟨0,none⟩
  simp only [floorEpoch,Option.isSome_none,Bool.false_eq_true,ite_false,Nat.zero_add] at bound count
  split at bound <;> omega

/-- Logical projections of the gateway's one mutable Map. A disconnect
    drops the client from all its deliveries. A wire reply names exactly one key. -/
abbrev Table (α : Type) := String → State α

def address : Action α → Option String
  | .reply w _ => some w.eventId
  | _ => none

def nextTable (table : Table α) (act : Action α) : Table α := fun k => (transition k (table k) act).1

def history : List (Action α) → Table α → List (String × Entry α)
  | [],_ => []
  | act::xs,table =>
    let emitted := (address act).bind fun k => ((transition k (table k) act).2.map (k,·))
    emitted.toList ++ history xs (nextTable table act)

def select (key : String) (records : List (String × Entry α)) :=
  records.filterMap (fun (k,e) => if key = k then some e else none)

private theorem addressed (id : String) (s : State α) (act : Action α)
    (e : Entry α) (hit : (transition id s act).2 = some e) : address act = some id := by
  obtain ⟨_,w,_,rfl,_,_,_,_,_,key,_⟩ := (entry_iff ..).mp hit
  simp [address,key]

theorem history_at_key (key : String) (xs : List (Action α)) (table : Table α) :
    select key (history xs table) = entries key xs (table key) := by
  induction xs generalizing table with
  | nil => rfl
  | cons act xs ih =>
    simp only [history,select,List.filterMap_append,entries]
    change _ ++ select key (history xs (nextTable table act)) = _
    rw [ih]
    apply congrArg (· ++ entries key xs (nextTable table act key))
    cases h : address act with
    | none =>
      cases he : (transition key (table key) act).2 with
      | none => rfl
      | some e => have bad := addressed _ _ _ _ he; simp [h] at bad
    | some k =>
      by_cases eq : key = k
      · subst k
        cases he : (transition key (table key) act).2 <;> simp [he]
      · cases he : (transition key (table key) act).2 with
        | some e => exact False.elim (eq (Option.some.inj ((addressed _ _ _ _ he).symm.trans h)))
        | none => cases other : (transition k (table k) act).2 <;> simp [eq]

theorem interleaved_retries_use_distinct_registrations (key : String) (xs : List (Action α)) (table : Table α) :
    (select key (history xs table)).Pairwise (fun a b => a.epoch < b.epoch) := by
  rw [history_at_key]
  exact distinct_registrations_per_body ..

theorem interleaved_retries_require_new_asks (key : String) (xs : List (Action α)) :
    (select key (history xs (fun _ => ⟨0,none⟩))).length ≤ registrations key xs ⟨0,none⟩ := by
  rw [history_at_key]
  exact retries_bounded_by_registrations ..

private theorem unique_keys (records : List (String × Entry α))
    (perKey : ∀ k, (select k records).Pairwise (fun a b => a.epoch < b.epoch)) :
    (records.map (fun (k,e) => (k,e.epoch))).Nodup := by
  induction records with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨key,e⟩ := head
    simp only [List.map_cons,List.nodup_cons]
    constructor
    · intro mem
      obtain ⟨⟨k,f⟩,prior,eq⟩ := List.mem_map.mp mem
      change (k,f.epoch) = (key,e.epoch) at eq
      obtain ⟨rfl,stamp⟩ := Prod.mk.inj eq
      have ordered := perKey k
      simp [select] at ordered
      exact (Nat.ne_of_lt (ordered.1 _ prior)) stamp.symm
    · apply ih
      intro k
      have ordered := perKey k
      by_cases same : k = key
      · subst k; simp [select] at ordered; exact ordered.2
      · simpa [select,same] using ordered

/-- In the order the gateway processes answers, two permitted native entries
    can never use the same (wire ID, registration lifetime) pair. -/
theorem no_approval_reuse (xs : List (Action α)) (table : Table α) :
    ((history xs table).map (fun (k,e) => (k,e.epoch))).Nodup := by
  exact unique_keys _ (fun k => interleaved_retries_use_distinct_registrations k xs table)

/-- Asynchronous guards can delay or suppress native entries after a gateway
    settlement. Restricting and reordering those continuations preserves the bound. -/
theorem reordered_body_schedule_safe (xs : List (Action α)) (table : Table α)
    (kept actual : List (String × Nat))
    (retained : kept.Sublist ((history xs table).map (fun (k,e) => (k,e.epoch))))
    (schedule : actual.Perm kept) : actual.Nodup := by
  exact schedule.nodup_iff.mpr ((no_approval_reuse xs table).sublist retained)

private def pendingEntry (s : State α) : Option (Entry α) :=
  s.pending.map (fun t => ⟨s.epoch,t.capture⟩)

private def issued (id : String) (s : State α) : Action α → Option (Entry α)
  | .register k t =>
    if id = k && !Pure.lifetimeOccupied s.pending.isSome then some ⟨s.epoch + 1,t.capture⟩ else none
  | _ => none

def installations (id : String) : List (Action α) → State α → List (Entry α)
  | [],_ => []
  | act::xs,s => (issued id s act).toList ++ installations id xs (transition id s act).1

private theorem continuation_origin (id : String) (s : State α) (act : Action α) (e : Entry α)
    (live : pendingEntry (transition id s act).1 = some e) :
    pendingEntry s = some e ∨ issued id s act = some e := by
  cases s with
  | mk n p =>
    cases act with
    | register k t =>
      cases p <;> by_cases h : id = k <;> simp_all [transition,issued,pendingEntry,Pure.lifetimeOccupied]
    | deliver k c =>
      cases p <;> by_cases h : id = k <;> simp_all [transition,pendingEntry,issued]
    | disconnect c => cases p <;> simp_all [transition,pendingEntry,issued]
    | cancel k g =>
      by_cases h : id = k ∧ n = g <;> simp_all [transition,issued,pendingEntry,Pure.lifetimeIgnoreCancel]
    | reply w a =>
      cases p with
      | none => simp [transition,pendingEntry] at live
      | some t =>
        cases hp : (step id (some t.clients) w a).1 <;> simp_all [transition,pendingEntry,issued]

private theorem entries_issued (id : String) (xs : List (Action α)) (s : State α) (e : Entry α)
    (member : e ∈ entries id xs s) : pendingEntry s = some e ∨ e ∈ installations id xs s := by
  induction xs generalizing s with
  | nil => simp [entries] at member
  | cons act xs ih =>
    simp only [entries,List.mem_append,Option.mem_toList] at member
    simp only [installations,List.mem_append,Option.mem_toList]
    rcases member with hit|later
    · obtain ⟨t,_,_,_,hp,_,_,_,_,_,_,_,_,_,rfl⟩ := (entry_iff ..).mp hit
      exact Or.inl (by simp [pendingEntry,hp])
    · rcases ih _ later with inherited|installed
      · rcases continuation_origin _ _ _ _ inherited with old|fresh
        · exact Or.inl old
        · exact Or.inr (Or.inl fresh)
      · exact Or.inr (Or.inr installed)

/-- Each permit in a history begun with an empty registry has a real install
    of the same execution capture at that wire ID and registration epoch. -/
theorem authorized_capture_was_installed (key : String) (xs : List (Action α)) (e : Entry α)
    (member : e ∈ select key (history xs (fun _ => ⟨0,none⟩))) :
    e ∈ installations key xs ⟨0,none⟩ := by
  rw [history_at_key] at member
  simpa [pendingEntry] using entries_issued key xs ⟨0,none⟩ e member

private def normalTicket (c : Capture α) : Ticket α :=
  ⟨c,⟨true,true,"ask",false,false,false,""⟩,⟨true,false,false,false,false,false,true,false,true⟩,[0]⟩

private def approve (key : String) : Action α :=
  .reply ⟨"owner","answer",false,some 0,0,0,key⟩ (.result "allowed-once")

/-- Two independent affirmative decisions permit the same public operation
    twice. No ID collision, failed check or stale response is needed. -/
theorem separately_approved_retries (c : Capture α) (retryToken : Nat) :
    let retry := {c with token := retryToken}
    let trace := [.register "one" (normalTicket c), approve "one",
                  .register "two" (normalTicket retry), approve "two"]
    history trace (fun _ => ⟨0,none⟩) = [("one",⟨1,c⟩),("two",⟨1,retry⟩)] := by
  have go : admitsBody "ask" ⟨true,true,"ask",false,false,false,"allowed-once"⟩
      ⟨true,false,false,false,false,false,true,false,true⟩ = true := by simp [tool_body_iff,accepted,runnable]
  simp [history,approve,address,nextTable,transition,normalTicket,Pure.lifetimeOccupied,step,
    allowed,Pure.replyInteractionDenied,Pure.replyPrincipalDenied,Pure.dshIgnoreReply,bodyOn,go]

end HarnessSecurity.ApprovalLifetime
