// Encode observations of JS values at comparator entry. The expected equality
// result is never used to build a tree or a lookup table.
module.exports = function recordFixture(roots) {
  const ids = new Map();
  const keys = new Set();
  const definitions = [];
  const objects = [];
  const text = s => "[" + Array.from({length:s.length}, (_,i) => s.charCodeAt(i)).join(",") + "]";
  function id(v) {
    if (!ids.has(v)) ids.set(v, ids.size);
    return ids.get(v);
  }
  function value(v) {
    if (v === undefined) return ".undef";
    if (v === null) return ".null";
    if (typeof v === "string") return "(.string " + text(v) + ")";
    if (typeof v === "boolean") return "(.boolean " + v + ")";
    if (typeof v === "function") return "(.function " + id(v) + ")";
    if (typeof v === "number" && Number.isFinite(v)) {
      const buf = Buffer.alloc(8);
      buf.writeDoubleBE(v);
      return "(finiteNumber 0x" + buf.toString("hex") + ")";
    }
    if (typeof v === "object") return "(.object " + id(v) + ")";
    throw Error("Expected a finite credential value");
  }
  const visited = new Set();
  function tree(v) {
    if (v === null || typeof v !== "object") return "(.scalar " + value(v) + " rfl)";
    const name = "t" + id(v);
    if (visited.has(v)) return name;
    visited.add(v);
    objects.push(v);
    const own = Object.keys(v);
    const entries = own.map(k => { keys.add(k); return "(" + text(k) + "," + tree(v[k]) + ")"; });
    definitions.push("let " + name + " := fields " + id(v) + " " + Array.isArray(v) + " [" + entries.join(",") + "]; ");
    return name;
  }
  roots.forEach(tree);
  const rows = objects.map(v => {
    const properties = [...keys].filter(k => k in v).map(k => "(" + text(k) + "," + value(v[k]) + ")");
    return "(" + id(v) + ",(" + Array.isArray(v) + "," + Object.keys(v).length + ",[" + properties.join(",") + "]))";
  });
  return {
    bindings: definitions.join("") + "let heap := fixtureHeap [" + rows.join(",") + "]; ",
    tree
  };
};
module.exports.lean = [
  "open HarnessSecurity.RecordEquality",
  "private def fields (id : Nat) (arr : Bool) (entries : List (Text × Tree)) : Tree :=",
  "  .node id arr (entries.map Prod.fst) fun k => (entries.lookup k.val).getD (.scalar .undef rfl)",
  "private def fixtureHeap (rows : List (Nat × (Bool × Nat × List (Text × Value)))) : Heap :=",
  "  let row := fun (id : Nat) => (rows.lookup id).getD (false,0,[])",
  "  ⟨fun i => (row i).1,fun i => (row i).2.1,fun i k => (row i).2.2.lookup k⟩"
];
