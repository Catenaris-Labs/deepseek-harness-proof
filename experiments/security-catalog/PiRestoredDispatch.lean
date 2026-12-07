import PiRestoredResources
import PiSearchDefaults
import PiWriteLookup

namespace HarnessSecurity.PiRestoredDispatch
open Lean PiInvocation PiStockSession PiRestoreTools PiRestoredResources

/-- The exact registration under this name, including a later definition which
    shadows a builtin. Restoration only supplies names, never implementations. -/
theorem restored_registration (cfg : Config) (s : Session) (extra : List Tool)
    (newActive : String → Bool) (initial : List String) (parts : List (List Char))
    (present nonempty : Bool) (fresh : Json) (uuid : Nat → String) (fuel : Nat) (route : Route)
    (c : Call) (g : Gates) (codec : Codec) (ready : Bool) (h : Host) (out : Outcome)
    (e : PiInvocation.Entry)
    (loaded : resume cfg s extra newActive initial parts present nonempty fresh uuid fuel route c g codec ready h = some out)
    (entered : out.entry = some e) :
    ∃ disk back, opened parts present nonempty fresh uuid = some disk ∧ branch disk fuel = some back ∧
      PiEditAuthority.permittedName cfg (base s ++ extra) c.name
        (origin (policy cfg s extra newActive) initial back.reverse route) ∧
      allowed cfg c.name = true ∧ e.tool.name = c.name ∧
      (extra.reverse.find? (fun t => t.name == c.name)).or
        ((base s).reverse.find? (fun t => t.name == c.name)) = some e.tool ∧
      e.id = c.id ∧ (∃ raw, codec.prepare e.tool c.raw = some raw ∧ codec.validate e.tool raw = some e.args) ∧
      (g.hook = true → g.hookReturned = true ∧ g.hookAbort = false ∧ g.blocked = false) := by
  obtain ⟨disk,file,rest⟩ := Option.bind_eq_some_iff.mp loaded
  obtain ⟨back,walk,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj eq
  obtain ⟨reg,perm,id,args,hook⟩ := all_entries_authorized _ _ _ _ _ _ _ _ _ _ entered
  obtain ⟨ok,name,_⟩ := (registered_iff ..).mp reg
  rw [registry_by_name,ok,List.reverse_append,List.find?_append] at reg
  exact ⟨disk,back,file,walk,perm,ok,name,by simpa using reg,id,args,hook⟩

/-- Factory names come from createAllToolDefinitions and the two bundled
    extension registrations. Actor-specific definition/schema identities are
    obtained from the same session in both cases. -/
inductive Provider
  | builtin (name factory : String)
  | bundled (name extensionName : String)
  deriving DecidableEq, Repr

def Provider.name : Provider → String
  | .builtin n _ | .bundled n _ => n

def Provider.tool (s : Session) : Provider → Tool
  | .builtin n f | .bundled n f => ⟨n,s.definition f,s.schema f⟩

def providers := PiStockFactories.base.map (fun (n,f) => Provider.builtin n f) ++
  PiBundledSurface.declarations.map (fun r => Provider.bundled r.toolName r.extensionName)

theorem factory_names : providers.map Provider.name =
    ["read","bash","powershell","edit","write","grep","find","ls","codemode","tool_search"] := rfl

def named (name : String) := providers.find? (fun p => p.name == name)

theorem static_definition (s : Session) (cfg : Config) (name : String) :
    let cat := PiSearchDefaults.staticCatalog s cfg
    (cat.extensions.reverse.find? (fun t => t.name == name)).or
      ((base s).reverse.find? (fun t => t.name == name)) = (named name).map (Provider.tool s) := by
  by_cases member : name ∈ providers.map Provider.name
  · rw [factory_names] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h|h|h|h|h|h|h|h|h|h <;> subst name <;> rfl
  · have absent {p : Provider} (inList : p ∈ providers) : p.name ≠ name := by
      intro eq
      exact member (List.mem_map.mpr ⟨p,inList,eq⟩)
    have noProvider : named name = none := List.find?_eq_none.mpr (by
      intro p hp; simpa using absent hp)
    have catalog : (PiSearchDefaults.staticCatalog s cfg).all = providers.map (Provider.tool s) := rfl
    have exactName (p : Provider) : (p.tool s).name = p.name := by cases p <;> rfl
    have merge : (PiSearchDefaults.staticCatalog s cfg).all.reverse.find? (fun t => t.name == name) =
        ((PiSearchDefaults.staticCatalog s cfg).extensions.reverse.find? (fun t => t.name == name)).or
          ((base s).reverse.find? (fun t => t.name == name)) := by
      simp only [PiPendingTools.Catalog.all,List.reverse_append,List.find?_append]
      rfl
    dsimp only
    rw [noProvider,Option.map_none,←merge]
    apply List.find?_eq_none.mpr
    intro t ht
    change t ∈ (PiSearchDefaults.staticCatalog s cfg).all.reverse at ht
    rw [catalog,List.mem_reverse] at ht
    obtain ⟨p,mem,rfl⟩ := List.mem_map.mp ht
    simpa [exactName] using absent mem

theorem static_resumed (s : Session) (cfg : Config) (newActive : String → Bool) (initial : List String)
    (parts : List (List Char)) (present nonempty : Bool) (fresh : Json) (uuid : Nat → String)
    (fuel : Nat) (route : Route) (c : Call) (g : Gates) (codec : Codec) (ready : Bool)
    (h : Host) (out : Outcome) (e : PiInvocation.Entry) :
    let cat := PiSearchDefaults.staticCatalog s cfg
    resume cat.cfg s cat.extensions newActive initial parts present nonempty fresh uuid fuel route c g codec ready h = some out →
    out.entry = some e →
    ∃ disk back provider, opened parts present nonempty fresh uuid = some disk ∧ branch disk fuel = some back ∧
      named c.name = some provider ∧ e.tool = provider.tool s ∧ e.id = c.id ∧
      PiEditAuthority.permittedName cat.cfg cat.all c.name
        (origin (policy cat.cfg s cat.extensions newActive) initial back.reverse route) ∧
      (∃ raw, codec.prepare e.tool c.raw = some raw ∧ codec.validate e.tool raw = some e.args) ∧
      (g.hook = true → g.hookReturned = true ∧ g.hookAbort = false ∧ g.blocked = false) := by
  intro cat loaded entered
  obtain ⟨disk,back,file,walk,perm,_,_,reg,id,args,gate⟩ :=
    restored_registration _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ loaded entered
  change ((PiSearchDefaults.staticCatalog s cfg).extensions.reverse.find? _).or _ = some e.tool at reg
  rw [static_definition] at reg
  cases src : named c.name with
  | none => simp [src] at reg
  | some p =>
    exact ⟨disk,back,p,file,walk,rfl,(by simpa [src] using reg.symm),id,perm,args,gate⟩

/-- A restored branch cannot expose either bundled model-only tool to the
    nested dispatcher. Every entered definition on that route is one of the
    eight original factories and its name is explained by branch replay. -/
theorem static_nested_builtin (s : Session) (cfg : Config) (auto : String → Bool)
    (initial : List String) (parts : List (List Char)) (present nonempty : Bool) (fresh : Json)
    (uuid : Nat → String) (fuel : Nat) (c : Call) (g : Gates) (codec : Codec) (ready : Bool) (h : Host)
    (o : Outcome) (e : PiInvocation.Entry) :
    let cat := PiSearchDefaults.staticCatalog s cfg
    resume cat.cfg s cat.extensions auto initial parts present nonempty fresh uuid fuel .nested c g codec ready h = some o →
    o.entry = some e →
    ∃ disk back factory, opened parts present nonempty fresh uuid = some disk ∧ branch disk fuel = some back ∧
      (c.name,factory) ∈ PiStockFactories.base ∧ e.tool = (Provider.builtin c.name factory).tool s ∧
      ((back.reverse.filterMap systemDelta = [] ∧ c.name ∈ initial) ∨
        (back.reverse.filterMap systemDelta ≠ [] ∧ c.name ∈ recorded (back.reverse.filterMap systemDelta))) := by
  intro cat loaded entered
  obtain ⟨disk,back,p,file,walk,atKey,tool,_,perm,_,_⟩ := static_resumed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ loaded entered
  obtain ⟨keyMember,matchName⟩ : p ∈ providers ∧ p.name = c.name :=
    ⟨List.mem_of_find?_eq_some atKey,by simpa using List.find?_some atKey⟩
  have baseDirect : PiStockFactories.base.all (fun pair => cat.cfg.exposure pair.1 == "direct") = true := rfl
  have extOnly : PiBundledSurface.declarations.all (fun row => cat.cfg.exposure row.toolName == "model-only") = true := rfl
  rcases List.mem_append.mp keyMember with built | ext
  · obtain ⟨⟨n,f⟩,member,rfl⟩ := List.mem_map.mp built
    change n = c.name at matchName
    subst n
    have direct : cat.cfg.exposure c.name = "direct" := by simpa using List.all_eq_true.mp baseDirect _ member
    have source := builtin_from_branch cat.cfg s cat.extensions auto initial back.reverse .nested c.name
      (List.mem_map.mpr ⟨(c.name,f),member,rfl⟩) direct perm
    exact ⟨disk,back,f,file,walk,member,tool,source⟩
  · obtain ⟨row,member,rfl⟩ := List.mem_map.mp ext
    have kind : cat.cfg.exposure row.toolName = "model-only" := by simpa using List.all_eq_true.mp extOnly _ member
    change row.toolName = c.name at matchName
    rw [matchName] at kind
    have callable := (pi_callable_cases ..).mp perm
    change cat.cfg.exposure c.name = "codemode" ∨ cat.cfg.exposure c.name = "deferred" ∨
      cat.cfg.exposure c.name = "direct" ∧ _ at callable
    rw [kind] at callable
    simp at callable

/-- Observe the actual pre-callback filesystem lookup of the original writer.
    A different implementation has its own effects. Registration may still
    be pending. The lookup address exists even when realpath returns an error. -/
def writeKey (s : Session) (h : Host) (started : Bool) (o : Outcome) : Option String := do
  let .stock .write e _ := o | none
  guard (started && h.contextLive)
  let dest ← PiStockWrite.target h.paths s.cwd s.cwd (h.writeArgs e.args)
  return (PiWriteKeyProgram.getKey (fun path => h.paths.resolve [path]) h.queueKey dest).1

theorem resumed_write_key (cfg : Config) (s : Session) (extra : List Tool) (auto : String → Bool)
    (initial : List String) (parts : List (List Char)) (present nonempty : Bool) (fresh : Json)
    (uuid : Nat → String) (fuel : Nat) (route : Route) (c : Call) (g : Gates) (codec : Codec)
    (ready started : Bool) (h : Host) (o : Outcome) (key : String)
    (direct : cfg.exposure "write" = "direct")
    (loaded : resume cfg s extra auto initial parts present nonempty fresh uuid fuel route c g codec ready h = some o)
    (issued : writeKey s h started o = some key) :
    ∃ disk back, ∃ e : PiInvocation.Entry, ∃ raw dest, opened parts present nonempty fresh uuid = some disk ∧ branch disk fuel = some back ∧
      ((back.reverse.filterMap systemDelta = [] ∧ "write" ∈ initial) ∨
       (back.reverse.filterMap systemDelta ≠ [] ∧ "write" ∈ recorded (back.reverse.filterMap systemDelta))) ∧
      c.name = "write" ∧ e.tool = original s .write ∧ e.id = c.id ∧
      codec.prepare e.tool c.raw = some raw ∧ codec.validate e.tool raw = some e.args ∧
      (g.hook = true → g.hookReturned = true ∧ g.hookAbort = false ∧ g.blocked = false) ∧
      started = true ∧ h.contextLive = true ∧
      PiStockWrite.target h.paths s.cwd s.cwd (h.writeArgs e.args) = some dest ∧ key = h.paths.resolve [dest] := by
  cases o with
  | stopped | other => simp [writeKey] at issued
  | stock k e rs =>
    cases k <;> try {simp [writeKey] at issued; done}
    obtain ⟨disk,back,file,walk,source,name,tool,id,⟨raw,pre,valid⟩,hook,_⟩ :=
      resource_from_file _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ .write _ _ direct loaded
    obtain ⟨_,on,rest⟩ := Option.bind_eq_some_iff.mp issued
    obtain ⟨dest,path,ret⟩ := Option.bind_eq_some_iff.mp rest
    have running : started = true ∧ h.contextLive = true := by simpa [guard] using on
    exact ⟨disk,back,e,raw,dest,file,walk,source,name,tool,id,pre,valid,hook,running.1,running.2,path,
      by simpa [PiWriteLookup.queue_key_translation] using (Option.some.inj ret).symm⟩

end HarnessSecurity.PiRestoredDispatch
