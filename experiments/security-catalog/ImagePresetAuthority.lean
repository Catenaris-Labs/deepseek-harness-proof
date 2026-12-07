import WebDefaultAgent
import ImageStoreAuthority

namespace HarnessSecurity.ImagePresetAuthority
open ExecutorEntry ImageReadAuthority ImageStoreAuthority

/-- Read from the selected preset's native executor and FS registration, using
    the same frame and mount tests as the original read_image body. -/
def entries (preset : String) (windows profile : Bool) (actor scope native ptc i : Nat) (calls : List Call)
    (gate : String) (q : Approval.Question) (st : Approval.Stages) (frames : Call → Frame)
    (h : ImageReadAuthority.Host) : List Request := Id.run do
  let some _ := rootBody (stock preset scope native ptc) [actor,scope] calls i gate q st | return []
  let some c := calls[i]? | return []
  if c.name != "read_image" || !(WebFsSurface.tools preset windows profile h.mounted).contains c.name then return []
  return requests h actor (frames c)

theorem shipped_declarations :
    WebDefaultAgent.preset = "standard" ∧ WebDefaultAgent.attachmentProvider = "@deepseek-ai/dsh-attachment-local" := by
  decide

private theorem unmounted (h : ImageReadAuthority.Host) (actor : Nat) (f : Frame) (off : h.mounted = false) :
    requests h actor f = [] := by
  cases result : ready h actor f with
  | none => simp [requests,result]
  | some t => have live := (source_root _ _ _ _ result).2.1; simp_all

theorem default_entries (windows profile : Bool) (actor scope native ptc i : Nat) (calls : List Call)
    (gate : String) (q : Approval.Question) (st : Approval.Stages) (frames : Call → Frame)
    (h : ImageReadAuthority.Host) :
    entries WebDefaultAgent.preset windows profile actor scope native ptc i calls gate q st frames h =
      fromSlot actor scope native ptc i calls gate q st frames h := by
  have registry : stock WebDefaultAgent.preset scope native ptc = stock "minimal" scope native ptc := rfl
  have imageMember (mounted : Bool) :
      "read_image" ∈ WebFsSurface.tools WebDefaultAgent.preset windows profile mounted ↔ mounted = true := by
    rw [WebFsSurface.stock_tools _ _ _ _ (by decide)]
    cases mounted <;> decide
  cases dispatch : rootBody (stock "minimal" scope native ptc) [actor,scope] calls i gate q st with
  | none => simp [entries,fromSlot,registry,dispatch]
  | some executor =>
    cases pos : calls[i]? with
    | none => simp [entries,fromSlot,registry,dispatch,pos]
    | some c =>
      by_cases image : c.name = "read_image"
      · cases attached : h.mounted <;>
          simp [entries,fromSlot,registry,dispatch,pos,image,imageMember,attached,unmounted]
      · simp [entries,fromSlot,registry,dispatch,pos,image]

/-- The actual default Web preset, authorized slot, source read, normalized
    bytes and final link operands, including partial executions ending in error. -/
theorem default_link (windows profile : Bool) (actor scope native ptc i : Nat) (calls : List Call)
    (gate : String) (q : Approval.Question) (st : Approval.Stages) (frames : Call → Frame)
    (h : ImageReadAuthority.Host) (s : Store) (r : ImageStoreIR.Reply) (events src dest reply)
    (ran : SlotTrace (entries WebDefaultAgent.preset windows profile actor scope native ptc i calls gate q st frames h)
      s r events) (seen : (Resource.link src dest,reply) ∈ events) :
    (gate = "allow" ∨ gate = "ask" ∧ Approval.accepted q) ∧ Approval.runnable st ∧
    ∃ c t dir chunks media bs, calls[i]? = some c ∧ c.name = "read_image" ∧
      h.cwd actor (frames c).signal = some dir ∧
      h.resolve (dir.getD h.defaultCwd) (frames c).path (frames c).signal = some t ∧
      h.chunks t.key (frames c).signal (ImageReadSource.cap h.imageLimit h.messageLimit) = some chunks ∧
      s.detect chunks.flatten = some media ∧ s.normalize chunks.flatten media = some bs ∧
      validDigest (s.sha256 bs) = true ∧ src = temporary s ∧ dest = target s (s.sha256 bs) := by
  rw [default_entries] at ran
  exact slot_link_authority _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ran seen

end HarnessSecurity.ImagePresetAuthority
