import Model.Session
import Model.WireBytes

namespace Model.DescriptorIO

open scoped Model.WireBytes

/-- One already-open regular file and one established TCP stream. Replacement
    installs a fresh inode at the path. Overwriting keeps the path's inode. -/
structure State where
  held : List UInt8 := [65]
  path : List UInt8 := [65]
  sameInode : Bool := true
  captured : Option (List UInt8) := none
  received : List UInt8 := []
  eof : Bool := false
  deriving Lean.ToJson

inductive DescriptorOp | replace (bytes : List UInt8) | overwrite (bytes : List UInt8) | capture | sendHeld | sendPath | shutdown
  deriving Lean.FromJson

def append (s : State) (bytes : List UInt8) : State :=
  if s.eof then s else {s with received := s.received ++ bytes}

def step (s : State) : DescriptorOp → State
  | .replace bytes => {s with path := bytes, sameInode := false}
  | .overwrite bytes => {s with path := bytes, held := if s.sameInode then bytes else s.held}
  | .capture => {s with captured := some s.path}
  | .sendHeld => append s s.held
  | .sendPath => append s s.path
  | .shutdown => {s with eof := true}

def machine : Smh.Machine State DescriptorOp := ⟨{},step⟩

def transferView (s : State) : TransferState :=
  ⟨s.path,s.captured.map (fun v => (none,v))⟩

/-- Snapshot-based delivery projects from the actual split between pathname,
    held descriptor and copied bytes. Sending and shutdown leave it untouched. -/
def snapshotProjection : Smh.Refinement machine
    (⟨transferView {},transferMachine.step⟩ : Smh.Machine TransferState FileEvent) where
  state := transferView
  event
    | .capture => some (.openUrl none)
    | .replace bytes => some (.replace bytes)
    | .overwrite bytes => some (.replace bytes)
    | _ => none
  init := rfl
  step s e := by cases e <;> try rfl
                 all_goals cases h : s.eof <;> simp [machine,step,append,h,transferView]

theorem retired_inode_survives (s : State) (different : s.sameInode = false) (ops : List DescriptorOp) :
    let final := machine.runFrom s ops
    final.sameInode = false ∧ final.held = s.held := by
  induction ops generalizing s with
  | nil => exact ⟨different,rfl⟩
  | cons e es ih =>
    have next : (step s e).sameInode = false ∧ (step s e).held = s.held := by
      cases e <;> cases h : s.eof <;> simp [step,append,h,different]
    exact ⟨(ih _ next.1).1,(ih _ next.1).2.trans next.2⟩

theorem eof_seals_received_bytes (s : State) (closed : s.eof = true) (ops : List DescriptorOp) :
    let final := machine.runFrom s ops
    final.eof = true ∧ final.received = s.received := by
  induction ops generalizing s with
  | nil => exact ⟨closed,rfl⟩
  | cons e es ih =>
    have next : (step s e).eof = true ∧ (step s e).received = s.received := by
      cases e <;> simp [step,append,closed]
    exact ⟨(ih _ next.1).1,(ih _ next.1).2.trans next.2⟩

def frames (ops : List DescriptorOp) := machine.replay step ops

end Model.DescriptorIO
