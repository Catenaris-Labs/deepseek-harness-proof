import PiRestoredDispatch
import PiEditNodeAdapters

namespace HarnessSecurity.PiEditNode
open Lean PiInvocation PiStockSession PiRestoreTools PiRestoredResources PiEditNodeAdapters

/-- Node sees the resolved lookup operand first. Its answer is a queue key;
    the operations inside the lock still receive the original resolved target. -/
def locked (p : PiStockWrite.Paths) (h : PiEditAuthority.Host) (a : PiEditAuthority.Args)
    (dest : String) : List Event :=
  let (operand,key) := PiWriteKeyProgram.getKey (fun path => p.resolve [path]) h.resolveKey dest
  .realpath operand :: (match key with
    | some k => if h.turn k then (PiEditAuthority.callback h a dest).map lower else []
    | none => [])

def admission (p : PiStockWrite.Paths) (cwd ctx : String) (started : Bool)
    (args : Option PiEditAuthority.Args) : Option (PiEditAuthority.Args × String) := do
  let a ← args
  guard (started && !a.edits.isEmpty)
  let dest ← PiStockWrite.target p cwd ctx ⟨a.path,""⟩
  return (a,dest)

def events (p : PiStockWrite.Paths) (cwd ctx : String) (started : Bool)
    (h : PiEditAuthority.Host) (args : Option PiEditAuthority.Args) : List Event :=
  (admission p cwd ctx started args).toList.flatMap fun (a,dest) => locked p h a dest

theorem admission_iff (p cwd ctx started args a dest) :
    admission p cwd ctx started args = some (a,dest) ↔
      args = some a ∧ started = true ∧ a.edits.isEmpty = false ∧
      PiStockWrite.target p cwd ctx ⟨a.path,""⟩ = some dest := by
  cases args with
  | none => simp [admission]
  | some item =>
    cases path : PiStockWrite.target p cwd ctx ⟨item.path,""⟩ <;>
      cases started <;> cases empty : item.edits.isEmpty <;> simp_all [admission,guard] <;> grind

def reflects (p : PiStockWrite.Paths) (h : PiEditAuthority.Host) (a : PiEditAuthority.Args)
    (dest : String) (ev : Event) : Prop :=
  ev = .realpath (p.resolve [dest]) ∨
  ∃ key req, PiStockWrite.queueKey (p.resolve [dest]) (h.resolveKey (p.resolve [dest])) = some key ∧
    h.turn key = true ∧ req ∈ PiEditAuthority.callback h a dest ∧ req.path = dest ∧ ev = lower req

theorem locked_iff (p h a dest ev) : ev ∈ locked p h a dest ↔ reflects p h a dest ev := by
  simp only [locked,PiWriteLookup.queue_key_translation,reflects,List.mem_cons]
  cases key : PiStockWrite.queueKey (p.resolve [dest]) (h.resolveKey (p.resolve [dest])) with
  | none => simp
  | some k =>
    cases turn : h.turn k with
    | false => simp [turn]
    | true =>
      simp [turn]
      constructor
      · rintro (first | ⟨req,mem,rfl⟩)
        · exact Or.inl first
        · exact Or.inr ⟨req,mem,PiEditAuthority.callback_target h a dest req mem,rfl⟩
      · rintro (first | ⟨req,mem,_,rfl⟩)
        · exact Or.inl first
        · exact Or.inr ⟨req,mem,rfl⟩

/-- Characterize issue of a write, even if writeFile later rejects or the
    last poll observes cancellation. Host.read supplies the decoded BOM/text. -/
theorem callback_write_iff (h : PiEditAuthority.Host) (a : PiEditAuthority.Args)
    (path dest : String) (text : PiEditSplice.Units) :
    PiEditAuthority.Request.write dest text ∈ PiEditAuthority.callback h a path ↔
      h.poll 0 = false ∧ h.accessible path = true ∧ h.poll 1 = false ∧ h.poll 2 = false ∧
      ∃ bom raw, h.read path = some (bom,raw) ∧
        (PiEditMatch.afterRead h.nfkc raw bom (h.editsAtMatch a.edits) path a.path
          h.diffReturned (h.poll 3) h.writeReturned (h.poll 4)).request = some (dest,text) := by
  cases p0 : h.poll 0 <;> cases access : h.accessible path <;> cases p1 : h.poll 1 <;>
    simp [PiEditAuthority.callback,p0,access,p1]
  cases read : h.read path with
  | none => simp
  | some pair =>
    obtain ⟨bom,raw⟩ := pair
    cases h.poll 2 <;> simp

def issued (s : Session) (h : Host) (started : Bool) : Outcome → List Event
  | .stock .edit e _ => events h.paths s.cwd s.cwd (started && h.contextLive) h.editHost (h.editArgs e.args)
  | _ => []

theorem resumed_authority (cfg : Config) (s : Session) (extra : List Tool) (auto : String → Bool)
    (initial : List String) (parts : List (List Char)) (present nonempty : Bool) (fresh : Json)
    (uuid : Nat → String) (fuel : Nat) (route : Route) (c : Call) (g : Gates) (codec : Codec)
    (ready started : Bool) (h : Host) (o : Outcome) (ev : Event)
    (direct : cfg.exposure "edit" = "direct")
    (loaded : resume cfg s extra auto initial parts present nonempty fresh uuid fuel route c g codec ready h = some o)
    (seen : ev ∈ issued s h started o) :
    ∃ disk back, ∃ e : PiInvocation.Entry, ∃ raw a dest,
      opened parts present nonempty fresh uuid = some disk ∧ branch disk fuel = some back ∧
      ((back.reverse.filterMap systemDelta = [] ∧ "edit" ∈ initial) ∨
       (back.reverse.filterMap systemDelta ≠ [] ∧ "edit" ∈ recorded (back.reverse.filterMap systemDelta))) ∧
      c.name = "edit" ∧ e.tool = original s .edit ∧ e.id = c.id ∧
      codec.prepare e.tool c.raw = some raw ∧ codec.validate e.tool raw = some e.args ∧
      (g.hook = true → g.hookReturned = true ∧ g.hookAbort = false ∧ g.blocked = false) ∧
      started = true ∧ h.contextLive = true ∧ h.editArgs e.args = some a ∧ a.edits.isEmpty = false ∧
      PiStockWrite.target h.paths s.cwd s.cwd ⟨a.path,""⟩ = some dest ∧ reflects h.paths h.editHost a dest ev := by
  cases o with
  | stopped | other => simp [issued] at seen
  | stock k e rs =>
    cases k <;> try {simp [issued] at seen; done}
    obtain ⟨disk,back,file,walk,source,name,tool,id,⟨raw,pre,valid⟩,hook,_⟩ :=
      resource_from_file _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ .edit _ _ direct loaded
    change ev ∈ events _ _ _ _ _ _ at seen
    unfold events at seen
    cases adm : admission h.paths s.cwd s.cwd (started && h.contextLive) (h.editArgs e.args) with
    | none => simp [adm] at seen
    | some pair =>
      obtain ⟨a,dest⟩ := pair
      obtain ⟨data,on,nonempty,path⟩ := (admission_iff ..).mp adm
      obtain ⟨start,live⟩ := Bool.and_eq_true_iff.mp on
      exact ⟨disk,back,e,raw,a,dest,file,walk,source,name,tool,id,pre,valid,hook,start,live,data,nonempty,
        path,(locked_iff ..).mp (by simpa [adm] using seen)⟩

/-- Erase the extra queue lookup and the Node flags. Recover the *entire*
    earlier callback trace in order, also on partial executions. -/
def erase : Event → Option PiEditAuthority.Request
  | .realpath _ => none
  | .access path _ => some (.access path)
  | .readFile path => some (.read path)
  | .writeFile path data _ => some (.write path data)

private theorem erase_adapters (xs : List PiEditAuthority.Request) :
    (xs.map lower).filterMap erase = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [lower,erase,ih]

theorem body_refinement (p : PiStockWrite.Paths) (cwd ctx : String) (h : PiEditAuthority.Host)
    (a : PiEditAuthority.Args) :
    (events p cwd ctx true h (some a)).filterMap erase = PiEditAuthority.run p cwd ctx h a := by
  cases adm : admission p cwd ctx true (some a) with
  | none =>
    have skip : ∀ dest, a.edits.isEmpty = false → PiStockWrite.target p cwd ctx ⟨a.path,""⟩ ≠ some dest := by
      intro dest nonempty path
      have ok := (admission_iff p cwd ctx true (some a) a dest).mpr ⟨rfl,rfl,nonempty,path⟩
      rw [adm] at ok
      contradiction
    cases empty : a.edits.isEmpty with
    | true => simp [events,adm,PiEditAuthority.run,empty]
    | false =>
      cases path : PiStockWrite.target p cwd ctx ⟨a.path,""⟩ with
      | none => simp [events,adm,PiEditAuthority.run,empty,path]
      | some dest => exact False.elim (skip dest empty path)
  | some pair =>
    obtain ⟨item,dest⟩ := pair
    obtain ⟨same,_,empty,path⟩ := (admission_iff ..).mp adm
    cases Option.some.inj same
    cases key : PiStockWrite.queueKey (p.resolve [dest]) (h.resolveKey (p.resolve [dest])) with
    | none => simp [events,adm,PiEditAuthority.run,empty,path,locked,PiWriteLookup.queue_key_translation,key,erase]
    | some k =>
      cases turn : h.turn k <;>
        simp [events,adm,PiEditAuthority.run,empty,path,locked,PiWriteLookup.queue_key_translation,key,turn,erase]
      exact erase_adapters _

/-- Replace the write-event witness by the matcher decision and the actual
    text argument to fsWriteFile. This conclusion concerns issuance, including
    writes that subsequently fail. No successful-write premise is needed. -/
theorem write_contents (p : PiStockWrite.Paths) (h : PiEditAuthority.Host) (a : PiEditAuthority.Args)
    (dest address : String) (data : PiEditSplice.Units) (encoding : String)
    (hit : reflects p h a dest (.writeFile address data encoding)) :
    address = dest ∧ encoding = "utf-8" ∧ h.accessible dest = true ∧
    ∃ bom raw decision, h.read dest = some (bom,raw) ∧
      PiEditMatch.plan (PiEditMatch.fuzzy h.nfkc) (PiEditSplice.norm raw) (h.editsAtMatch a.edits) = some decision ∧
      h.diffReturned = true ∧ h.poll 3 = false ∧
      data = bom ++ PiEditSplice.written raw ((PiEditSplice.gaps 0 decision.effective).getD []) := by
  rcases hit with impossible | ⟨_,req,_,_,mem,path,adapter⟩
  · contradiction
  cases req with
  | access | read => contradiction
  | write d t =>
    change d = dest at path
    subst d
    change Event.writeFile address data encoding = .writeFile dest t "utf-8" at adapter
    injection adapter with addressEq dataEq encodingEq
    subst address data encoding
    obtain ⟨_,ok,_,_,bom,raw,read,issued⟩ := (callback_write_iff ..).mp mem
    cases empty : (h.editsAtMatch a.edits).isEmpty with
    | true => simp [PiEditMatch.afterRead,empty] at issued
    | false =>
      cases plan : PiEditMatch.plan (PiEditMatch.fuzzy h.nfkc) (PiEditSplice.norm raw) (h.editsAtMatch a.edits) with
      | none => simp [PiEditMatch.afterRead,empty,plan] at issued
      | some decision =>
        cases diff : h.diffReturned <;> cases poll : h.poll 3 <;>
          simp [PiEditMatch.afterRead,empty,plan,diff,PiEditSplice.finish,poll] at issued
        exact ⟨rfl,rfl,ok,bom,raw,decision,read,plan,rfl,rfl,issued.symm⟩

theorem fresh_authority (s : Session) (ext : Bool) (route : PiFreshPermissions.Route)
    (c : Call) (g : Gates) (codec : Codec) (ready started : Bool) (h : Host) (ev : Event) :
    let cat := (PiFreshPermissions.startup s ext).catalog
    let o := observe cat.cfg s cat.extensions (PiFreshPermissions.origin s ext route) c g codec ready h
    ev ∈ issued s h started o →
    ∃ e : PiInvocation.Entry, ∃ raw a dest, o.entry = some e ∧ c.name = "edit" ∧ e.tool = original s .edit ∧
      e.id = c.id ∧ codec.prepare e.tool c.raw = some raw ∧ codec.validate e.tool raw = some e.args ∧
      (g.hook = true → g.hookReturned = true ∧ g.hookAbort = false ∧ g.blocked = false) ∧
      started = true ∧ h.contextLive = true ∧ h.editArgs e.args = some a ∧ a.edits.isEmpty = false ∧
      PiStockWrite.target h.paths s.cwd s.cwd ⟨a.path,""⟩ = some dest ∧ reflects h.paths h.editHost a dest ev := by
  intro cat o seen
  cases result : o with
  | stopped | other => simp [result,issued] at seen
  | stock k e rs =>
    cases k <;> try {simp [result,issued] at seen; done}
    obtain ⟨name,tool,id,_,⟨raw,pre,valid⟩,_,hook,_,_⟩ := stock_authority _ _ _ _ _ _ _ _ _ _ _ _ result
    rw [result] at seen
    change ev ∈ events _ _ _ _ _ _ at seen
    unfold events at seen
    cases adm : admission h.paths s.cwd s.cwd (started && h.contextLive) (h.editArgs e.args) with
    | none => simp [adm] at seen
    | some pair =>
      obtain ⟨a,dest⟩ := pair
      obtain ⟨data,on,nonempty,path⟩ := (admission_iff ..).mp adm
      obtain ⟨start,live⟩ := Bool.and_eq_true_iff.mp on
      exact ⟨e,raw,a,dest,rfl,name,tool,id,pre,valid,hook,start,live,data,nonempty,path,
        (locked_iff ..).mp (by simpa [adm] using seen)⟩

end HarnessSecurity.PiEditNode
