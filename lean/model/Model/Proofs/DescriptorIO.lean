import Model.DescriptorIO
import Model.Session
import Model.Proofs.Session
import Model.WireBytes

namespace Model.DescriptorIO

open scoped Model.WireBytes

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

end Model.DescriptorIO
