import ScheduleAuthority
import SchedulePage

namespace HarnessSecurity.ScheduleReads
open ScheduleAuthority

inductive Read
  | entries
  | get (id : String)
  deriving DecidableEq, BEq

/-- At issue of the table request. The filter and slice in list operate on
    already-enumerated rows. Domain opening may fail before either read. -/
def atTable (opened : Bool) : Request → Option Read
  | .view id => if opened then some (.get id) else none
  | .list _ limit offset =>
    if SchedulePage.valid limit offset && opened then some .entries else none
  | _ => none

def read (g : String) (q : Approval.Question) (st : Approval.Stages) (f : Frame) (opened : Bool) :=
  (dispatched g q st f).bind (atTable opened)

theorem table_read_iff (g : String) (q : Approval.Question) (st : Approval.Stages) (f : Frame)
    (opened : Bool) (op : Read) :
    read g q st f opened = some op ↔
      (g = "allow" ∨ g = "ask" ∧ Approval.accepted q) ∧ Approval.runnable st ∧
      f.selected = some f.args.operation ∧ f.name = ScheduleSource.toolName f.args.operation ∧
      (∃ a, f.caller = some a ∧ a.runtimeDepth = some 0 ∧ a.headerDepth = 0) ∧ opened = true ∧
      (match f.args with
       | .view id => op = .get id
       | .list _ limit offset => SchedulePage.valid limit offset = true ∧ op = .entries
       | _ => False) := by
  have delivery (a : Caller) (signal : String) (args : Args) :
      (service a signal args).bind (atTable opened) = some op ↔ opened = true ∧
        (match args with
         | .view id => op = .get id
         | .list _ limit offset => SchedulePage.valid limit offset = true ∧ op = .entries
         | _ => False) := by
    cases args with
    | view id => cases opened <;> simp [service, atTable, eq_comm]
    | list active limit offset =>
      cases opened <;> cases valid : SchedulePage.valid limit offset <;> simp [service, atTable, valid, eq_comm]
    | create => simp [service, atTable]
    | edit id del v patch => cases del <;> cases empty : patch.empty <;> simp [service, atTable, empty]
  constructor
  · intro hit
    obtain ⟨r, sent, observed⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨auth, run, selected, name, a, caller, depth, header, call⟩ := (request_iff ..).mp sent
    exact ⟨auth, run, selected, name, ⟨a, caller, depth, header⟩,
      (delivery a f.signal f.args).mp (Option.bind_eq_some_iff.mpr ⟨r, call, observed⟩)⟩
  · rintro ⟨auth, run, selected, name, ⟨a, caller, depth, header⟩, yes, expected⟩
    obtain ⟨r, call, observed⟩ := Option.bind_eq_some_iff.mp ((delivery a f.signal f.args).mpr ⟨yes, expected⟩)
    exact Option.bind_eq_some_iff.mpr ⟨r, (request_iff ..).mpr
      ⟨auth, run, selected, name, a, caller, depth, header, call⟩, observed⟩

theorem model_batch_read (preset : String) (actor scope native ptc : Nat) (calls : List ExecutorEntry.Call)
    (i : Nat) (g : String) (q : Approval.Question) (st : Approval.Stages) (f : Frame)
    (opened : Bool) (op : Read) (namePreserved : ∀ c, calls[i]? = some c → c.name = f.name)
    (hit : (fromBatch preset actor scope native ptc calls i g q st f).bind (atTable opened) = some op) :
    (calls.map ExecutorEntry.Call.id).Nodup ∧ preset ≠ "ptc" ∧
      ∃ c, calls[i]? = some c ∧ c.name = ScheduleSource.toolName f.args.operation ∧
        read g q st f opened = some op := by
  obtain ⟨r, slot, readAtTable⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨unique, nativePreset, c, position, name, sent⟩ := batch_origin _ _ _ _ _ _ _ _ _ _ _ _ namePreserved slot
  exact ⟨unique, nativePreset, c, position, name, Option.bind_eq_some_iff.mpr ⟨r, sent, readAtTable⟩⟩

end HarnessSecurity.ScheduleReads
