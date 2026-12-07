import ImageReadAuthority
import ImageStoreTrace

namespace HarnessSecurity.ImageStoreAuthority
open ExecutorEntry ImageReadAuthority ImageStoreIR ImageStoreProgram ImageStoreTrace

/-- The host supplies Node's resolved home, UUID, join and SHA-256 primitive.
    The file name returned by the tool is never a component of either path. -/
structure Store where
  home : String
  uuid : String
  join : List String → String
  sha256 : List UInt8 → String
  maxBytes : Nat
  detect : List UInt8 → Option String
  normalize : List UInt8 → String → Option (List UInt8)

/-- ensureReference accepts exactly 64 lowercase hex digits after "sha256:".
    saveImage constructs that prefix itself. -/
def validDigest (hex : String) :=
  hex.length == 64 && hex.toList.all (fun c => "0123456789abcdef".toList.contains c)

/-- Bytes ready to enter storage after prepareImageFile and commit validation.
    The host hash is a pure function on the observed, stable buffer contents. -/
def prepared (s : Store) (input : Saved) : Option (List UInt8) := do
  guard (!input.bytes.isEmpty && input.bytes.length ≤ s.maxBytes)
  let media ← s.detect input.bytes
  guard (media = input.media)
  let data ← s.normalize input.bytes media
  guard (validDigest (s.sha256 data))
  return data

inductive Resource
  | home (path : String)
  | directory (path boundary : String)
  | createExclusive (temp : String) (mode : Nat)
  | writeHandle (temp : String) (bytes : List UInt8)
  | syncHandle (temp : String)
  | closeHandle (temp : String)
  | link (temp target : String)
  | checkDigest (target expected : String)
  | unlink (temp : String)
  | chmod (target : String) (mode : Nat)
  | syncDirectory (path : String)
  deriving BEq, DecidableEq, Repr

def root (s : Store) := s.join (s.home :: rootParts)
def staging (s : Store) := s.join [root s,tempDir]
def temporary (s : Store) := s.join [staging s,s.uuid]
def objectDir (s : Store) := s.join [root s,objects]
def shard (s : Store) (d : String) := s.join [root s,objects,(d.take prefixSize).toString]
def target (s : Store) (d : String) := s.join [root s,objects,(d.take prefixSize).toString,d]

def operand (s : Store) (bytes : List UInt8) : Op → Resource
  | .home => .home s.home
  | .stagingDir => .directory (staging s) s.home
  | .create => .createExclusive (temporary s) createMode
  | .write => .writeHandle (temporary s) bytes
  | .flush => .syncHandle (temporary s)
  | .close => .closeHandle (temporary s)
  | .objectDir => .directory (shard s (s.sha256 bytes)) s.home
  | .link => .link (temporary s) (target s (s.sha256 bytes))
  | .hashExisting => .checkDigest (target s (s.sha256 bytes)) (s.sha256 bytes)
  | .unlinkStage => .unlink (temporary s)
  | .protect => .chmod (target s (s.sha256 bytes)) finalMode
  | .syncShard => .syncDirectory (shard s (s.sha256 bytes))
  | .syncObjects => .syncDirectory (objectDir s)

def lower (s : Store) (bs : List UInt8) (trace : Trace) :=
  trace.map fun (op, reply) => (operand s bs op, reply)

/-- Outcomes observable at this backend after preparing an admitted slot.
    Callback admission/commit validation may also abort before storage IO.
    Stage-digest and IO outcomes are nondeterministic host observations. -/
def SlotTrace (entries : List Request) (s : Store) (r : ImageStoreIR.Reply) (events : List (Resource × ImageStoreIR.Reply)) : Prop :=
  ∃ p bs matchesDigest t, Request.save p ∈ entries ∧ prepared s p = some bs ∧
    (r,t) ∈ paths (program matchesDigest) ∧ events = lower s bs t

theorem backend_execution (entries : List Request) (s : Store) (p : Saved) (bs : List UInt8)
    (submitted : Request.save p ∈ entries) (ready : prepared s p = some bs)
    (host : ImageStoreIR.Host) (history : Trace) (b : Bool) :
    let actual := execute host history (program b)
    SlotTrace entries s actual.1 (lower s bs actual.2) :=
  ⟨p,bs,b,_,submitted,ready,execution_covered host history _,rfl⟩

theorem slot_requests_authorized (actor scope native ptc i : Nat) (calls : List Call) (gate : String)
    (q : Approval.Question) (st : Approval.Stages) (frames : Call → Frame) (h : ImageReadAuthority.Host)
    (s : Store) (r : ImageStoreIR.Reply) (events)
    (ran : SlotTrace (fromSlot actor scope native ptc i calls gate q st frames h) s r events) :
    (gate = "allow" ∨ gate = "ask" ∧ Approval.accepted q) ∧ Approval.runnable st ∧
    ∃ c t chunks p bs b ops, calls[i]? = some c ∧ c.name = "read_image" ∧
      h.chunks t (frames c).signal (ImageReadSource.cap h.imageLimit h.messageLimit) = some chunks ∧
      p.bytes = chunks.flatten ∧ prepared s p = some bs ∧ (r,ops) ∈ paths (program b) ∧
      events = lower s bs ops := by
  obtain ⟨p,bs,b,ops,issued,ready,member,eq⟩ := ran
  obtain ⟨gateOK,stages,c,t,_,chunks,pos,name,_,_,_,_,_,read,raw,_,_,_⟩ :=
    attachment_origin _ _ _ _ _ _ _ _ _ _ _ _ issued
  exact ⟨gateOK,stages,c,t.key,chunks,p,bs,b,ops,pos,name,read,raw,ready,member,eq⟩

theorem slot_publication (entries : List Request) (s : Store) (events)
    (ran : SlotTrace entries s .ok events) :
    ∃ p bs existing, Request.save p ∈ entries ∧ prepared s p = some bs ∧
      events = lower s bs (publication existing) := by
  obtain ⟨p,bs,b,t,issued,ready,member,rfl⟩ := ran
  obtain ⟨_,h | h⟩ := success_origin _ _ member
  · exact ⟨p,bs,false,issued,ready,h ▸ rfl⟩
  · exact ⟨p,bs,true,issued,ready,h ▸ rfl⟩

theorem link_target (s : Store) (bs : List UInt8) (ops : Trace) (src dest : String) (reply : ImageStoreIR.Reply)
    (seen : (Resource.link src dest,reply) ∈ lower s bs ops) :
    src = temporary s ∧ dest = target s (s.sha256 bs) := by
  obtain ⟨⟨op,r⟩,_,equal⟩ := List.mem_map.mp seen
  cases op <;> simp_all [operand]

/-- A link observed even on a later failure identifies the approved slot,
    source read, actual normalizer result and destination handed to link. -/
theorem slot_link_authority (actor scope native ptc i : Nat) (calls : List Call) (gate : String)
    (q : Approval.Question) (st : Approval.Stages) (frames : Call → Frame) (h : ImageReadAuthority.Host)
    (s : Store) (r : ImageStoreIR.Reply) (events src dest reply)
    (ran : SlotTrace (fromSlot actor scope native ptc i calls gate q st frames h) s r events)
    (seen : (Resource.link src dest,reply) ∈ events) :
    (gate = "allow" ∨ gate = "ask" ∧ Approval.accepted q) ∧ Approval.runnable st ∧
    ∃ c t dir chunks media bs, calls[i]? = some c ∧ c.name = "read_image" ∧
      h.cwd actor (frames c).signal = some dir ∧
      h.resolve (dir.getD h.defaultCwd) (frames c).path (frames c).signal = some t ∧
      h.chunks t.key (frames c).signal (ImageReadSource.cap h.imageLimit h.messageLimit) = some chunks ∧
      s.detect chunks.flatten = some media ∧ s.normalize chunks.flatten media = some bs ∧
      validDigest (s.sha256 bs) = true ∧
      src = temporary s ∧ dest = target s (s.sha256 bs) := by
  obtain ⟨p,bs,_,ops,issued,prep,_,rfl⟩ := ran
  obtain ⟨ok,stages,c,t,dir,chunks,pos,name,_,_,cwd,resolved,_,source,bytes,_,_,_⟩ :=
    attachment_origin _ _ _ _ _ _ _ _ _ _ _ _ issued
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp prep
  obtain ⟨media,detected,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨normalizedBytes,normalized,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,hex,ret⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj ret
  exact ⟨ok,stages,c,t,dir,chunks,media,bs,pos,name,cwd,resolved,source,bytes ▸ detected,
    bytes ▸ normalized,by simpa [guard] using hex,link_target _ _ _ _ _ _ seen⟩

theorem final_denial (actor scope native ptc i : Nat) (calls : List Call)
    (q : Approval.Question) (st : Approval.Stages) (frames : Call → Frame) (h : ImageReadAuthority.Host)
    (s : Store) (r : ImageStoreIR.Reply) (events) :
    ¬ SlotTrace (fromSlot actor scope native ptc i calls "deny" q st frames h) s r events := by
  intro ran
  have gate := (slot_requests_authorized _ _ _ _ _ _ _ _ _ _ _ _ _ _ ran).1
  simp at gate

end HarnessSecurity.ImageStoreAuthority
