const [compiler, root, out] = process.argv.slice(2);
const {file, load, declarations} = require("./source-fixture.cjs")(compiler, root);
const {oracle} = require("./oracle.cjs");
const fixture = require("./record-equality-fixture.cjs");
require("./extract-record-equality.cjs")(compiler, root, out);

const src = file("credentials/credentials-local/src/index.ts");
const same = load(declarations(src, ["sameJsonValue"]), "sameJsonValue");
const shared = {first:"token", second:[3, null]};
const samples = [
  undefined, null, false, true, 0, -0, 0.1, Number.MIN_VALUE, Number.MAX_VALUE, -19,
  "", "token", "token2", "🦋", "\ud800", [], [0], [-0], [null], [false], ["a","b"], ["b","a"],
  {}, {first:"token"}, {first:"token2"}, shared, shared, {second:[3,null],first:"token"},
  {second:[null,3],first:"token"}, {kind:"grant",payload:shared}, {kind:"grant",payload:{...shared}},
  {kind:"api-key",env:{KEY:"val"}}, {kind:"api-key",env:{KEY:"next"}},
  {kind:"grant",payload:[shared,shared]}, {kind:"grant",payload:[{...shared},{...shared}]}
];
const model = fixture(samples);
const defs = [...fixture.lean,
  "private def data : Heap × List Tree := " + model.bindings + "(heap,[" + samples.map(model.tree).join(",") + "])"
];
const checks = oracle(out, "RecordEqualityObservations", "RecordEquality", defs);
for (const [i, left] of samples.entries()) {
  const expected = samples.map(right => same(left,right));
  checks.observe("((data.2.map (fun right => compareRecord data.1 data.2["+i+"]? (some right))).toArray == #[" + expected.join(",") + "])",true);
}
console.log("Credential comparator:", checks.write(), "rows,", samples.length ** 2, "pinned comparisons");
