import ImageReadSource
import WebFsSurface

namespace HarnessSecurity.ImageReadAuthority
open ExecutorEntry ImageReadSource

structure Target where
  key : String
  display : String
  deriving Repr, DecidableEq

structure Route where
  headerProvider : Option String
  headerModel : Option String
  agentProvider : Option String
  agentModel : Option String

def imageCapable (r : Route) (resolveInfo : String → String → Nat → Option (List String)) (signal : Nat) : Bool :=
  ((do
    let provider ← r.headerProvider.or r.agentProvider
    let model ← r.headerModel.or r.agentModel
    let modes ← resolveInfo provider model signal
    return modes.contains "image") : Option Bool).getD false

theorem capable_route (r : Route) (resolveInfo) (signal) (ok : imageCapable r resolveInfo signal = true) :
    ∃ provider model modes, r.headerProvider.or r.agentProvider = some provider ∧
      r.headerModel.or r.agentModel = some model ∧ resolveInfo provider model signal = some modes ∧ "image" ∈ modes := by
  cases p : r.headerProvider.or r.agentProvider <;> simp [imageCapable,p] at ok
  cases m : r.headerModel.or r.agentModel <;> simp [m] at ok
  rename_i provider model
  cases found : resolveInfo provider model signal <;> simp [found] at ok
  exact ⟨provider,model,_,rfl,rfl,found,ok⟩

/-- Observations of the executing agent's route, working-directory service,
    local path resolver and OS. Directory lookup and path resolution can throw.
    Chunks belong to the stream opened on the given key and signal. -/
structure Host where
  mounted : Bool
  route : Nat → Route
  resolveInfo : String → String → Nat → Option (List String)
  cwd : Nat → Nat → Option (Option String)
  defaultCwd : String
  nonblank : String → Bool
  extension : String → String
  accepts : String → Bool
  resolve : String → String → Nat → Option Target
  regular : Target → Nat → Bool
  statSize : String → Nat → Option Nat
  chunks : String → Nat → Nat → Option (List (List UInt8))
  basename : String → String
  imageLimit : Nat
  messageLimit : Nat

structure Frame where
  path : String
  signal : Nat
  stock : Bool -- Identity of the definition selected by tool resolution.

def ready (h : Host) (actor : Nat) (f : Frame) : Option Target := do
  guard (f.stock && h.mounted && h.nonblank f.path)
  let ext := h.extension f.path
  guard ((types.lookup ext).elim ext.isEmpty h.accepts)
  guard (imageCapable (h.route actor) h.resolveInfo f.signal)
  let directory ← h.cwd actor f.signal
  let t ← h.resolve (directory.getD h.defaultCwd) f.path f.signal
  guard (h.regular t f.signal)
  let size ← h.statSize t.key f.signal
  guard (size ≤ cap h.imageLimit h.messageLimit)
  return t

structure Saved where
  bytes : List UInt8
  media : String
  name : String
  deriving Repr, DecidableEq, BEq

/-- Original readWholeBytes loop, recording the successful Buffer.concat
    content. An oversized chunk is rejected before it is appended. -/
def collect (limit seen : Nat) : List (List UInt8) → Option (List UInt8)
  | [] => some []
  | chunk :: rest => do
    let count ← nextBytes seen chunk.length limit
    return chunk ++ (← collect limit count rest)

theorem collect_exact (limit seen : Nat) (chunks : List (List UInt8)) (ok : seen ≤ limit) :
    collect limit seen chunks = if seen + chunks.flatten.length ≤ limit then some chunks.flatten else none := by
  induction chunks generalizing seen with
  | nil => simp [collect,ok]
  | cons head tail ih =>
    simp only [List.flatten_cons,List.length_append]
    by_cases within : seen + head.length ≤ limit
    · have proceed : nextBytes seen head.length limit = some (seen + head.length) := by
        simp [nextBytes,show ¬ seen + head.length > limit by omega]
      rw [collect,proceed]
      change (collect limit (seen + head.length) tail).bind (fun more => some (head ++ more)) = _
      rw [ih _ within,Nat.add_assoc]
      split <;> rfl
    · have stop : nextBytes seen head.length limit = none := by simp [nextBytes,show seen + head.length > limit by omega]
      rw [collect,stop]
      split
      · omega
      · rfl

def saving (h : Host) (f : Frame) (t : Target) : Option Saved := do
  let chunks ← h.chunks t.key f.signal (cap h.imageLimit h.messageLimit)
  let data ← collect (cap h.imageLimit h.messageLimit) 0 chunks
  let declared := types.lookup (h.extension f.path)
  let mime ← declared.or (sniff data)
  guard (declared.isSome || h.accepts mime)
  return ⟨data,mime,h.basename t.display⟩

inductive Request
  | stream (key : String) (inclusiveEnd signal : Nat)
  | save (input : Saved)
  deriving Repr, DecidableEq, BEq

def requests (h : Host) (actor : Nat) (f : Frame) :=
  match ready h actor f with
  | none => []
  | some t => Request.stream t.key (cap h.imageLimit h.messageLimit) f.signal ::
      ((saving h f t).map Request.save).toList

def fromSlot (actor scope native ptc i : Nat) (calls : List Call) (gate : String) (q : Approval.Question)
    (st : Approval.Stages) (frames : Call → Frame) (h : Host) : List Request := Id.run do
  let some _ := rootBody (stock "minimal" scope native ptc) [actor,scope] calls i gate q st | return []
  let some c := calls[i]? | return []
  if c.name ≠ "read_image" then return []
  return requests h actor (frames c)

theorem source_root (h : Host) (actor : Nat) (f : Frame) (t : Target) (ok : ready h actor f = some t) :
    f.stock = true ∧ h.mounted = true ∧ imageCapable (h.route actor) h.resolveInfo f.signal = true ∧
    ∃ cwd size, h.cwd actor f.signal = some cwd ∧ h.resolve (cwd.getD h.defaultCwd) f.path f.signal = some t ∧
      h.regular t f.signal = true ∧ h.statSize t.key f.signal = some size ∧ size ≤ cap h.imageLimit h.messageLimit := by
  obtain ⟨_,live,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,route,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨cwd,dir,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨target,resolved,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,regular,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨size,observed,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,bounded,ret⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj ret
  have flags : f.stock = true ∧ h.mounted = true ∧ h.nonblank f.path = true := by
    simpa [guard,and_assoc] using live
  exact ⟨flags.1,flags.2.1,by simpa [guard] using route,cwd,size,dir,resolved,
    by simpa [guard] using regular,observed,by simpa [guard] using bounded⟩

theorem saved_bytes (h : Host) (f : Frame) (t : Target) (payload : Saved) (sent : saving h f t = some payload) :
    ∃ chunks, h.chunks t.key f.signal (cap h.imageLimit h.messageLimit) = some chunks ∧
      payload.bytes = chunks.flatten ∧ payload.bytes.length ≤ h.imageLimit ∧ payload.bytes.length ≤ h.messageLimit ∧
      payload.name = h.basename t.display ∧
      (types.lookup (h.extension f.path)).or (sniff payload.bytes) = some payload.media := by
  obtain ⟨chunks,source,rest⟩ := Option.bind_eq_some_iff.mp sent
  obtain ⟨data,collected,rest⟩ := Option.bind_eq_some_iff.mp rest
  rw [collect_exact _ _ _ (Nat.zero_le _)] at collected
  simp only [Nat.zero_add] at collected
  split at collected
  next bounded =>
    cases Option.some.inj collected
    obtain ⟨mime,media,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj ret
    exact ⟨chunks,source,rfl,le_trans bounded (min_le_left ..),le_trans bounded (min_le_right ..),rfl,media⟩
  next => cases collected

theorem slot_resource (actor scope native ptc i : Nat) (calls : List Call) (gate : String)
    (q : Approval.Question) (st : Approval.Stages) (frames : Call → Frame) (h : Host) (req : Request)
    (issued : req ∈ fromSlot actor scope native ptc i calls gate q st frames h) :
    (gate = "allow" ∨ gate = "ask" ∧ Approval.accepted q) ∧ Approval.runnable st ∧
    ∃ c t, calls[i]? = some c ∧ c.name = "read_image" ∧ ready h actor (frames c) = some t ∧
      (req = .stream t.key (cap h.imageLimit h.messageLimit) (frames c).signal ∨
       ∃ p, req = .save p ∧ saving h (frames c) t = some p) := by
  cases found : rootBody (stock "minimal" scope native ptc) [actor,scope] calls i gate q st with
  | none => simp [fromSlot,found] at issued
  | some executor =>
    obtain ⟨_,_,_,policy,stages⟩ := stock_body_authorized _ _ _ _ _ _ _ _ _ _ _ found
    cases pos : calls[i]? with
    | none => simp [fromSlot,found,pos] at issued
    | some c =>
      by_cases name : c.name = "read_image"
      · cases target : ready h actor (frames c) with
        | none => simp [fromSlot,found,pos,name,requests,target] at issued
        | some t =>
          refine ⟨policy,stages,c,t,rfl,name,target,?_⟩
          cases payload : saving h (frames c) t with
          | none => exact Or.inl (by simpa [fromSlot,found,pos,name,requests,target,payload] using issued)
          | some p =>
            obtain stream | save : req = _ ∨ req = _ := by simpa [fromSlot,found,pos,name,requests,target,payload] using issued
            · exact Or.inl stream
            · exact Or.inr ⟨p,save,rfl⟩
      · simp [fromSlot,found,pos,name] at issued

/-- From a saveImage submission, recover the approved batch slot, route and
    exact source stream. The attachment store may reject the submitted bytes. -/
theorem attachment_origin (actor scope native ptc i : Nat) (calls : List Call) (gate : String)
    (q : Approval.Question) (st : Approval.Stages) (frames : Call → Frame) (h : Host) (p : Saved)
    (issued : Request.save p ∈ fromSlot actor scope native ptc i calls gate q st frames h) :
    (gate = "allow" ∨ gate = "ask" ∧ Approval.accepted q) ∧ Approval.runnable st ∧
    ∃ c t dir chunks, calls[i]? = some c ∧ c.name = "read_image" ∧ (frames c).stock = true ∧
      c.name ∈ WebFsSurface.tools "minimal" false false h.mounted ∧
      h.cwd actor (frames c).signal = some dir ∧
      h.resolve (dir.getD h.defaultCwd) (frames c).path (frames c).signal = some t ∧
      imageCapable (h.route actor) h.resolveInfo (frames c).signal = true ∧
      h.chunks t.key (frames c).signal (cap h.imageLimit h.messageLimit) = some chunks ∧
      p.bytes = chunks.flatten ∧ p.bytes.length ≤ h.imageLimit ∧ p.bytes.length ≤ h.messageLimit ∧
      p.name = h.basename t.display := by
  obtain ⟨decision,stages,c,t,pos,name,prepared,stream | ⟨saved,same,submitted⟩⟩ :=
    slot_resource _ _ _ _ _ _ _ _ _ _ _ _ issued
  · cases stream
  · cases same
    obtain ⟨stock,mounted,route,dir,_,cwd,target,_,_,_⟩ := source_root _ _ _ _ prepared
    obtain ⟨chunks,data,bytes,imageSize,messageSize,label,_⟩ := saved_bytes _ _ _ _ submitted
    exact ⟨decision,stages,c,t,dir,chunks,pos,name,stock,
      (WebFsSurface.minimal_image ..).mpr ⟨mounted,name⟩,cwd,target,route,data,bytes,imageSize,messageSize,label⟩

end HarnessSecurity.ImageReadAuthority
