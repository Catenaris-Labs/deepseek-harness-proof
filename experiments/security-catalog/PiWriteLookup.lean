import PiFreshPermissions
import PiWriteKeyProgram

namespace HarnessSecurity.PiWriteLookup
open PiInvocation PiStockSession PiStockWrite

/-- Refine both observations of the translated method: the operand handed
    to realpath and the queue key eventually returned (or a propagated error). -/
theorem queue_key_translation (p : Paths) (read : String → Resolution) (dest : String) :
    PiWriteKeyProgram.getKey (fun path => p.resolve [path]) read dest =
      (p.resolve [dest], queueKey (p.resolve [dest]) (read (p.resolve [dest]))) := by
  cases h : read (p.resolve [dest]) <;> simp [PiWriteKeyProgram.getKey,queueKey,h]

/-- The first filesystem request of stock write. It is issued when asynchronous
    queue registration reaches getMutationQueueKey, before the queue callback
    tests cancellation, attempts mkdir, or calls writeFile. -/
def lookup (route : PermissionEntry.PiRoute) (tools : List Tool) (c : Call)
    (g : Gates) (codec : Codec) (ready registrationStarted : Bool) (stock : Nat)
    (fields : Nat → Args) (p : Paths) (cwd ctx : String) : Option String := do
  let e ← enter route tools c g codec ready
  guard (e.tool.name = "write" ∧ e.tool.definition = stock ∧ registrationStarted = true)
  let path ← target p cwd ctx (fields e.args)
  return p.resolve [path]

theorem lookup_iff (route tools c g codec ready started stock fields p cwd ctx key) :
    lookup route tools c g codec ready started stock fields p cwd ctx = some key ↔
    ∃ e dest, enter route tools c g codec ready = some e ∧ e.tool.name = "write" ∧
      e.tool.definition = stock ∧ started = true ∧ target p cwd ctx (fields e.args) = some dest ∧
      key = p.resolve [dest] := by
  cases hit : enter route tools c g codec ready with
  | none => simp [lookup,hit]
  | some e =>
    by_cases h : e.tool.name = "write" ∧ e.tool.definition = stock ∧ started = true
    · cases dest : target p cwd ctx (fields e.args) <;> simp [lookup,hit,h,dest,guard,eq_comm]
    · simp [lookup,hit,h,guard]
      grind

/-- Both fresh source routes use the actual write factory from this session.
    A failed realpath still issued a request for this operand. -/
theorem fresh_origin (s : Session) (ext : Bool) (route : PiFreshPermissions.Route)
    (c : Call) (g : Gates) (codec : Codec) (ready started : Bool)
    (fields : Nat → Args) (p : Paths) (key : String) :
    let cat := (PiFreshPermissions.startup s ext).catalog
    let args := PiStockRead.sourceTools cat.cfg cat.all (PiFreshPermissions.origin s ext route)
    lookup args.1 args.2 c g codec ready started (original s .write).definition fields p s.cwd s.cwd = some key →
    ∃ raw validated dest, c.name = "write" ∧ started = true ∧
      codec.prepare (original s .write) c.raw = some raw ∧
      codec.validate (original s .write) raw = some validated ∧
      (g.hook = true → g.hookReturned = true ∧ g.hookAbort = false ∧ g.blocked = false) ∧
      target p s.cwd s.cwd (fields validated) = some dest ∧ key = p.resolve [dest] := by
  intro cat args observed
  obtain ⟨e,dest,entered,name,_,reg,found,keyEq⟩ := (lookup_iff ..).mp observed
  obtain ⟨selected,⟨raw,pre,valid⟩,_,_,hook,_⟩ := (enter_iff ..).mp entered
  change selection (PiStockRead.sourceTools cat.cfg cat.all (PiFreshPermissions.origin s ext route)).2 c = some e.tool at selected
  rw [PiFreshPermissions.call_list] at selected
  obtain ⟨k,_,same⟩ := List.mem_map.mp (List.mem_of_find?_eq_some selected)
  have callName : c.name = "write" := (show e.tool.name = c.name by simpa using List.find?_some selected).symm.trans name
  have kName : k.name = "write" := (congrArg Tool.name same).trans name
  have isWrite : k = .write := by cases k <;> simp_all [Kind.name]
  subst k
  exact ⟨raw,e.args,dest,callName,reg,same ▸ pre,same ▸ valid,hook,found,keyEq⟩

/-- Exact path-policy obligation of an entered stock writer. A deployment can
    claim an extra path restriction for all admitted argument projections only
    when resolution of each such argument already satisfies the restriction.
    Registration is scheduled here; realpath need not have returned. -/
theorem resource_policy_iff (route tools c g codec ready stock p cwd ctx)
    (e : PiInvocation.Entry) (entered : enter route tools c g codec ready = some e)
    (name : e.tool.name = "write") (original : e.tool.definition = stock)
    (admitted : Args → Prop) (policy : String → Prop) :
    (∀ (fields : Nat → Args) key, admitted (fields e.args) →
      lookup route tools c g codec ready true stock fields p cwd ctx = some key → policy key) ↔
    (∀ args dest, admitted args → target p cwd ctx args = some dest → policy (p.resolve [dest])) := by
  constructor
  · intro all args dest allowed resolved
    exact all (fun _ => args) _ allowed ((lookup_iff ..).mpr ⟨e,dest,entered,name,original,rfl,resolved,rfl⟩)
  · intro all fields key allowed issued
    obtain ⟨entry,dest,hit,_,_,_,resolved,rfl⟩ := (lookup_iff ..).mp issued
    rw [entered] at hit
    cases Option.some.inj hit
    exact all _ _ allowed resolved

end HarnessSecurity.PiWriteLookup
