import ImageRegistration

namespace HarnessSecurity.ImageRegistryLink
open ImageReadAuthority ImageStoreAuthority ImageRegistration

/-- The path and signal belong to the execution presented to the tool. The
    stock-body flag is derived exclusively from the live dispatch lookup. -/
def frame (r : Registry) (s : Selection) (args : ExecutorEntry.Call → String × Nat) (c : ExecutorEntry.Call) : Frame :=
  ⟨(args c).1,(args c).2,(selected r s c.name).any (fun chosen => decide (chosen.2 = .fs))⟩

def entries (r : Registry) (s : Selection) (scope native ptc i : Nat) (calls : List ExecutorEntry.Call)
    (gate : String) (q : Approval.Question) (st : Approval.Stages) (args : ExecutorEntry.Call → String × Nat)
    (h : ImageReadAuthority.Host) :=
  ImagePresetAuthority.entries WebDefaultAgent.preset r.windows r.profile r.actor scope native ptc i calls gate q st
    (frame r s args) h

theorem link_origin (r : Registry) (selection : Selection) (scope native ptc i : Nat) (calls : List ExecutorEntry.Call)
    (gate : String) (q : Approval.Question) (st : Approval.Stages) (args : ExecutorEntry.Call → String × Nat)
    (h : ImageReadAuthority.Host) (store : Store) (reply : ImageStoreIR.Reply) (events src dest linkReply)
    (ran : SlotTrace (entries r selection scope native ptc i calls gate q st args h) store reply events)
    (linked : (Resource.link src dest,linkReply) ∈ events) :
    (gate = "allow" ∨ gate = "ask" ∧ Approval.accepted q) ∧ Approval.runnable st ∧
    ∃ c n, ∃ v : ScopedRegistration.Install, ∃ layer mounted reached binding t dir chunks media bytes,
      calls[i]? = some c ∧ c.name = "read_image" ∧
      selected r selection c.name = some (⟨v.entry.definition,some n⟩,.fs) ∧
      r.log[n]? = some (.fs,.install v) ∧ r.scopeFor v.context = layer ∧
      (layer = some r.actor ∨ layer = none ∨ ∃ p ∈ r.ancestors, layer = some p.1) ∧
      WebFsSurface.Change.fs mounted reached binding ∈ r.changes ∧ reached c.name = true ∧
      v = WebFsSurface.install c.name (binding c.name) ∧
      h.cwd r.actor (args c).2 = some dir ∧ h.resolve (dir.getD h.defaultCwd) (args c).1 (args c).2 = some t ∧
      h.chunks t.key (args c).2 (ImageReadSource.cap h.imageLimit h.messageLimit) = some chunks ∧
      store.normalize chunks.flatten media = some bytes ∧ src = temporary store ∧
      dest = target store (store.sha256 bytes) := by
  obtain ⟨ok,stage,c,t,dir,chunks,media,bs,pos,name,cwd,resolved,read,_,normalized,_,temp,dst⟩ :=
    ImagePresetAuthority.default_link _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ran linked
  obtain ⟨p,_,_,_,issued,_,_,_⟩ := ran
  unfold entries at issued
  rw [ImagePresetAuthority.default_entries] at issued
  obtain ⟨_,_,c',_,_,_,pos',_,stock,_⟩ := attachment_origin _ _ _ _ _ _ _ _ _ _ _ _ issued
  rw [pos] at pos'
  cases Option.some.inj pos'
  cases sel : selected r selection c.name with
  | none => simp [frame,sel] at stock
  | some pair =>
    obtain ⟨id,site⟩ := pair
    cases site with
    | other => simp [frame,sel] at stock
    | fs =>
      obtain ⟨n,v,layer,record,ident,validName,_,sc,within⟩ := selected_origin _ _ _ _ _ sel
      obtain ⟨mounted,reached,binding,inLog,on,_,factory⟩ := fs_factory _ _ _ record
      rw [validName] at on factory
      exact ⟨ok,stage,c,n,v,layer,mounted,reached,binding,t,dir,chunks,media,bs,pos,name,
        ident ▸ sel,record,sc,within,inLog,on,factory,cwd,resolved,read,normalized,temp,dst⟩

end HarnessSecurity.ImageRegistryLink
