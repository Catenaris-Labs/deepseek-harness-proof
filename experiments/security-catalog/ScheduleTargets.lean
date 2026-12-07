import ScheduleAuthority

namespace HarnessSecurity.ScheduleTargets
open ScheduleAuthority

inductive Destination
  | session (id : String)
  | once (reserved : String) (cwd preset : Option String)
  | fresh (cwd preset : Option String)
  deriving DecidableEq, Repr, BEq

structure Snapshot where
  creation : Bool
  archived : String → Bool
  live : String → Option Caller
  /-- none = stat failed, some none = no session, some (some n) = header depth n -/
  disk : String → Option (Option Nat)

def namedAllowed (s : Snapshot) (id : String) (reserve : Bool) : Bool :=
  if s.archived id then false else
    match s.live id with
    | some a => root a
    | none => match s.disk id with
      | none => false
      | some none => reserve && s.creation
      | some (some depth) => depth == 0

def arms (s : Snapshot) : Destination → Bool
  | .fresh .. => s.creation
  | .session id => namedAllowed s id false
  | .once id .. => namedAllowed s id true

def resolve (s : Snapshot) (uuid : String) : Target → Option Destination
  | .session id => if arms s (.session id) then some (.session id) else none
  | .newSession once cwd preset =>
    if s.creation && cwd != some "" && preset != some "" then
      some (if once then .once ("session-" ++ uuid) cwd preset else .fresh cwd preset)
    else none

theorem session_resolution (s : Snapshot) (uuid id : String) (d : Destination) :
    resolve s uuid (.session id) = some d ↔ arms s (.session id) = true ∧ d = .session id := by
  cases ok : arms s (.session id) <;> simp [resolve,ok,eq_comm]

theorem creation_resolution (s : Snapshot) (uuid : String) (once : Bool) (cwd preset : Option String)
    (d : Destination) : resolve s uuid (.newSession once cwd preset) = some d ↔
      s.creation = true ∧ cwd ≠ some "" ∧ preset ≠ some "" ∧
      d = (if once then .once ("session-" ++ uuid) cwd preset else .fresh cwd preset) := by
  cases once <;> simp [resolve,and_assoc] <;> grind

structure Creation where
  taskUuid : String
  reservedUuid : String
  initial : Snapshot
  queued : Snapshot
  recordOK : Bool
  tableReady : Bool
  abortedBefore : Bool
  abortedAfter : Bool
  schemaOK : Bool

structure Insert where
  key : String
  target : Destination
  involved : List String
  deriving DecidableEq, Repr, BEq

def participants (actor : String) (dest : Destination) : List String :=
  match dest with
  | .fresh .. => [actor]
  | .once id .. | .session id => if id = actor then [actor] else [actor,id]

theorem actor_recorded (actor : String) (d : Destination) : actor ∈ participants actor d := by
  cases d <;> simp [participants] <;> split <;> simp

/-- Observe tasks.put at issue; checkpoints here are the two actual signal
    polls on either side of target validation in the serialized callback. -/
def insert (c : Creation) : Request → Option Insert
  | .create _ _ _ target actor _ => do
    if !c.recordOK then none else
      let d ← resolve c.initial c.reservedUuid target
      if c.tableReady && !c.abortedBefore && arms c.queued d && !c.abortedAfter && c.schemaOK then
        some ⟨"schedule-" ++ c.taskUuid,d,participants actor d⟩
      else none
  | _ => none

theorem create_at_table (g : String) (q : Approval.Question) (st : Approval.Stages) (f : Frame)
    (title prompt rr : String) (choice : Choice) (c : Creation) (w : Insert)
    (args : f.args = .create title prompt rr choice)
    (hit : (dispatched g q st f).bind (insert c) = some w) :
    (g = "allow" ∨ g = "ask" ∧ Approval.accepted q) ∧ Approval.runnable st ∧
    ∃ a, f.caller = some a ∧ a.headerDepth = 0 ∧ a.runtimeDepth = some 0 ∧
      w.involved = participants a.session w.target ∧ w.key = "schedule-" ++ c.taskUuid ∧
      resolve c.initial c.reservedUuid (target a choice) = some w.target ∧ arms c.queued w.target = true ∧
      c.abortedBefore = false ∧ c.abortedAfter = false := by
  obtain ⟨r,atService,update⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨auth,run,_,_,a,caller,depth,header,serviceHit⟩ := (request_iff ..).mp atService
  rw [args] at serviceHit
  simp [service] at serviceHit
  subst r
  refine ⟨auth,run,a,caller,header,depth,?_⟩
  cases record : c.recordOK <;> simp [insert,record] at update
  obtain ⟨d,resolved,emitted⟩ := Option.bind_eq_some_iff.mp update
  split at emitted <;> simp_all
  subst w
  simp_all

theorem this_session_at_table (g : String) (q : Approval.Question) (st : Approval.Stages) (f : Frame)
    (title prompt rr : String) (c : Creation) (w : Insert)
    (args : f.args = .create title prompt rr .thisSession)
    (hit : (dispatched g q st f).bind (insert c) = some w) :
    ∃ a, f.caller = some a ∧ w.target = .session a.session ∧
      w.involved = [a.session] ∧ namedAllowed c.initial a.session false = true ∧
      namedAllowed c.queued a.session false = true := by
  obtain ⟨_,_,a,caller,_,_,people,_,resolved,armed,_,_⟩ := create_at_table g q st f title prompt rr _ c w args hit
  obtain ⟨first,eq⟩ := (session_resolution ..).mp resolved
  exact ⟨a,caller,eq,by simpa [eq,participants] using people,first,by simpa [eq,arms] using armed⟩

theorem named_target (s : Snapshot) (id : String) (reserve : Bool) :
    namedAllowed s id reserve = true ↔ s.archived id = false ∧
      ((∃ a, s.live id = some a ∧ root a = true) ∨
       (s.live id = none ∧ (s.disk id = some (some 0) ∨
         (s.disk id = some none ∧ reserve = true ∧ s.creation = true)))) := by
  cases archived : s.archived id <;> cases agent : s.live id <;>
    simp [namedAllowed,archived,agent]
  cases s.disk id <;> simp
  rename_i depth
  cases depth <;> simp

end HarnessSecurity.ScheduleTargets
