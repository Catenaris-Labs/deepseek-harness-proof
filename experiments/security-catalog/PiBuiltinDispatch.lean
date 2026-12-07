import PiRestoredResources

namespace HarnessSecurity.PiBuiltinDispatch
open PiInvocation PiStockSession PiRestoredResources

/-- Identify the stock implementation by its last registration under this name.
    A later extension registration dispatches to its own implementation. -/
def requests (name : String) (extra : List Tool) (body : Nat → List α) (out : Outcome) : List α :=
  match out.entry with
  | none => []
  | some e => if e.tool.name = name ∧ extra.reverse.find? (fun t => t.name == name) = none
      then body e.args else []

structure Authorized (cfg : Config) (s : Session) (extra : List Tool) (o : PiStockRead.Origin)
    (c : Call) (g : Gates) (codec : Codec) (e : PiInvocation.Entry) (t : Tool) : Prop where
  selected : e.tool = t
  name : c.name = t.name
  id : e.id = c.id
  permitted : PiEditAuthority.permittedName cfg (base s ++ extra) c.name o
  checked : ∃ raw, codec.prepare t c.raw = some raw ∧ codec.validate t raw = some e.args
  hook : g.hook = true → g.hookReturned = true ∧ g.hookAbort = false ∧ g.blocked = false

theorem request_authority (cfg : Config) (s : Session) (extra : List Tool) (o : PiStockRead.Origin)
    (c : Call) (g : Gates) (codec : Codec) (ready : Bool) (h : Host) (t : Tool)
    (factory : (base s).reverse.find? (fun u => u.name == t.name) = some t)
    (body : Nat → List α) (req : α)
    (seen : req ∈ requests t.name extra body (observe cfg s extra o c g codec ready h)) :
    ∃ e, (observe cfg s extra o c g codec ready h).entry = some e ∧
      Authorized cfg s extra o c g codec e t ∧ req ∈ body e.args := by
  cases chosen : (observe cfg s extra o c g codec ready h).entry with
  | none => simp [requests,chosen] at seen
  | some e =>
    simp only [requests,chosen] at seen
    split at seen
    · rename_i original
      obtain ⟨reg, perm, id, checked, veto⟩ := all_entries_authorized _ _ _ _ _ _ _ _ _ _ chosen
      have name := ((registered_iff ..).mp reg).2.1.symm.trans original.1
      rw [name, registry_by_name, List.reverse_append, List.find?_append, original.2, factory] at reg
      have selected : e.tool = t := by split at reg <;> simp_all
      exact ⟨e,rfl,⟨selected,name,id,perm,selected ▸ checked,veto⟩,seen⟩
    · cases seen

theorem veto_excludes_requests (cfg : Config) (s : Session) (extra : List Tool) (o : PiStockRead.Origin)
    (c : Call) (g : Gates) (codec : Codec) (ready : Bool) (h : Host)
    (hook : g.hook = true) (blocked : g.blocked = true) (name : String) (body : Nat → List α) :
    requests name extra body (observe cfg s extra o c g codec ready h) = [] := by
  cases chosen : (observe cfg s extra o c g codec ready h).entry with
  | none => simp [requests,chosen]
  | some e =>
    obtain ⟨_,_,_,_,veto⟩ := all_entries_authorized _ _ _ _ _ _ _ _ _ _ chosen
    have allowed := (veto hook).2.2
    simp [blocked] at allowed

theorem resumed_request_authority (cfg : Config) (s : Session) (extra : List Tool)
    (initial : List String) (newActive : String → Bool) (parts : List (List Char))
    (present nonempty : Bool) (fresh : Lean.Json) (uuid : Nat → String) (fuel : Nat) (route : Route)
    (c : Call) (g : Gates) (codec : Codec) (ready : Bool) (h : Host) (t : Tool)
    (factory : (base s).reverse.find? (fun u => u.name == t.name) = some t)
    (body : Nat → List α) (out : Outcome) (req : α)
    (restored : resume cfg s extra newActive initial parts present nonempty fresh uuid fuel route c g codec ready h = some out)
    (seen : req ∈ requests t.name extra body out) :
    ∃ disk back e, opened parts present nonempty fresh uuid = some disk ∧ branch disk fuel = some back ∧
      out.entry = some e ∧ Authorized cfg s extra (origin (policy cfg s extra newActive) initial back.reverse route)
        c g codec e t ∧ req ∈ body e.args := by
  obtain ⟨disk,file,rest⟩ := Option.bind_eq_some_iff.mp restored
  obtain ⟨back,walk,result⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj result
  obtain ⟨e,entry,cert,effect⟩ := request_authority _ _ _ _ _ _ _ _ _ _ factory _ _ seen
  exact ⟨disk,back,e,file,walk,entry,cert,effect⟩

end HarnessSecurity.PiBuiltinDispatch
