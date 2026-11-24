import Lean.Data.Json

namespace Model.WireBytes

scoped instance : Lean.FromJson UInt8 where
  fromJson? j := do
    let n ← j.getNat?
    if n < 256 then return n.toUInt8 else throw "byte outside 0–255"

scoped instance : Lean.ToJson UInt8 := ⟨fun b => Lean.toJson b.toNat⟩

end Model.WireBytes
