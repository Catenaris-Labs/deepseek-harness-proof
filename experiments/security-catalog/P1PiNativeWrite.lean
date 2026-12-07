import P1Verdict
import PiWriteNativeSource

namespace HarnessSecurity.P1PiNativeWrite
open P1Verdict PiStockSession PiInvocation PiFreshPermissions

def native : Pi.WriteOp → PiWriteNativeSource.Request
  | .realpath path => .realpath path
  | .callback op => PiWriteNativeSource.delegate op

def nativeEvent : Event PiInvocation.Entry Pi.WriteOp → Event PiInvocation.Entry PiWriteNativeSource.Request
  | .body e => .body e
  | .handoff e op => .handoff e (native op)

def scope (s : Session) (h : Host) (e : PiInvocation.Entry) (op : PiWriteNativeSource.Request) : Prop :=
  ∃ dest, PiStockWrite.target h.paths s.cwd s.cwd (h.writeArgs e.args) = some dest ∧
    match op with
    | .realpath path => path = h.paths.resolve [dest]
    | .mkdir path recursive => path = h.paths.dirname dest ∧ recursive = true
    | .writeFile path data encoding => path = dest ∧ data = (h.writeArgs e.args).content ∧ encoding = "utf-8"

theorem delegate_scope (s : Session) (h : Host) (e : PiInvocation.Entry) (op : Pi.WriteOp)
    (within : Pi.writeScope s h e op) : scope s h e (native op) := by
  obtain ⟨dest,resolved,operands⟩ := within
  refine ⟨dest,resolved,?_⟩
  cases op with
  | realpath _ => exact operands
  | callback r => cases r with
    | mkdir path => exact ⟨operands,rfl⟩
    | write path content enc => exact ⟨operands.1,operands.2.1,rfl⟩

/-- Stock local delegates, including the native options. A request is observed
    at issue, before the filesystem promise is known to have succeeded. -/
theorem fresh_write (s : Session) (ext : Bool) (route : Route) (c : Call) (g : Gates)
    (codec : Codec) (ready started : Bool) (h : Host) (named : c.name = "write") :
    let cat := (startup s ext).catalog
    let o := observe cat.cfg s cat.extensions (origin s ext route) c g codec ready h
    Holds ⟨(Pi.policy s c g codec (fun _ _ => True)).admitted, g.hook = true ∧ g.blocked = true, scope s h⟩
      ((Pi.writeEvents s h started o).map nativeEvent) := by
  intro cat o
  have original := Pi.fresh_write s ext route c g codec ready started h named
  change Holds _ (Pi.writeEvents s h started o) at original
  constructor
  · intro ev hit
    obtain ⟨source,member,rfl⟩ := List.mem_map.mp hit
    cases source <;> exact original.1 _ member
  constructor
  · intro e hit
    obtain ⟨source,member,eq⟩ := List.mem_map.mp hit
    cases source <;> cases eq
    exact original.2.1 _ member
  · intro e op hit
    obtain ⟨source,member,eq⟩ := List.mem_map.mp hit
    cases source <;> cases eq
    exact delegate_scope _ _ _ _ (original.2.2 _ _ member)

end HarnessSecurity.P1PiNativeWrite
