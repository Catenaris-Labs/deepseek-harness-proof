// Observe list and load on the same upstream instance across several calls.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const [compiler, pi, out] = process.argv.slice(2);
const fixture = require("./source-fixture.cjs")(compiler, pi);
const { ts, only } = require("../lemmascript-catalog/source.cjs")(compiler);
const { graph } = require("./credential-record-file-compare.cjs");
const text = fixture.file("coding-agent/src/utils/text.ts");
const stripBom = fixture.load(fixture.declarations(text, ["splitBom", "stripBom"]), "stripBom");
const owner = only(
  fixture.file("coding-agent/src/core/auth-storage.ts"),
  (n) => ts.isClassDeclaration(n) && n.name?.text === "ReadOnlyAuthStorage",
);
const lines = [
  "import PiReadonly",
  "open HarnessSecurity.CredentialListIR HarnessSecurity.PiReadonly",
  "open HarnessSecurity.CredentialRecordFile (Heap)",
];
const q = JSON.stringify;
const list = (xs) => "[" + xs.join(",") + "]";
const pair = ([k, v]) => "(" + q(k) + "," + q(v) + ")";
const cacheView = (value) =>
  value === undefined ? "none" : "(some " + list(Object.entries(value).map(([k, v]) => pair([k, v.type]))) + ")";
const known = new Map();
function declare(disk) {
  const key = JSON.stringify(disk);
  if (known.has(key)) return known.get(key);
  const name = "disk" + known.size;
  let term,
    size = 1;
  if (disk.absent) term = ".missing";
  else if (disk.failure !== undefined) term = ".error " + q(disk.failure);
  else {
    try {
      const parsed = JSON.parse(stripBom(disk.file));
      const g = graph(parsed);
      size = g.size;
      term = ".decoded (" + g.heap + ") " + g.start;
    } catch (error) {
      if (!(error instanceof SyntaxError)) throw error;
      term = ".error " + q(error.message);
    }
  }
  lines.push("private def " + name + " : Disk " + size + " := " + term);
  known.set(key, name);
  return name;
}
let count = 0;
async function series(requests) {
  let disk, didRead, trace;
  const Store = fixture.methods(owner, ["load", "list"], {
    stripBom,
    readFileSync(file, encoding) {
      assert.equal(file, "auth.json");
      assert.equal(encoding, "utf-8");
      assert.equal(didRead, false);
      didRead = true;
      if (disk.absent) throw Object.assign(new Error("missing"), { code: "ENOENT" });
      if (disk.failure !== undefined) {
        if (disk.nonError) throw disk.failure;
        throw new Error(disk.failure);
      }
      return disk.file;
    },
  });
  const store = new Store();
  store.authPath = "auth.json";
  store.load = function () {
    trace.push(".read .piLoad");
    return Store.prototype.load.call(this);
  };
  for (const req of requests) {
    disk = req.disk;
    trace = [];
    didRead = false;
    const before = cacheView(store.data);
    let checks = 0;
    const guard = req.guards;
    const options = guard
      ? {
          signal: {
            throwIfAborted() {
              trace.push(".guardSignal");
              const reason = guard[checks++];
              if (reason) throw new Error(reason);
            },
          },
        }
      : undefined;
    let outcome;
    try {
      const rows = await store.list(options);
      outcome = ".fulfilled " + list(rows.map((r) => list(Object.entries(r).map(pair))));
    } catch (e) {
      outcome = ".rejected " + q(String(e));
    }
    const guards = list((guard ?? []).map((s) => (s ? "some " + q("Error: " + s) : "none")));
    lines.push(
      "#guard list " +
        before +
        " " +
        declare(disk) +
        " " +
        Boolean(guard) +
        " " +
        guards +
        " == ⟨⟨" +
        list(trace) +
        ", " +
        outcome +
        "⟩," +
        cacheView(store.data) +
        "," +
        didRead +
        "⟩",
    );
    count++;
  }
}
const docs = [
  { file: "{}" },
  { file: "null" },
  { file: "true" },
  { file: "3" },
  { file: '"text"' },
  { file: "[]" },
  { absent: true },
  { failure: "cannot read" },
  { failure: "plain thrown value", nonError: true },
  { file: "{" },
  { file: '\uFEFF{"a":{"type":"api_key"},"b":{"type":"oauth","access":"","refresh":"r","expires":0}}' },
  { file: '{"a":{"type":"oauth","access":"a","refresh":"r","expires":1e400}}' },
];
for (const value of [
  null,
  [],
  false,
  "bad",
  {},
  { type: "other" },
  { type: "api_key", key: 0 },
  { type: "api_key", key: null },
  { type: "api_key", key: "", env: {} },
  { type: "api_key", env: { type: "value", A: "" } },
  { type: "api_key", env: { A: "s", B: 7 } },
  { type: "api_key", env: null },
  { type: "api_key", env: [] },
  { type: "oauth", access: 5, refresh: "z", expires: 9 },
  { type: "oauth", access: "x", expires: 9 },
  { type: "oauth", access: "x", refresh: "r", expires: "0" },
]) {
  docs.push({ file: JSON.stringify({ z: { type: "api_key", key: "first" }, 2: value, 10: { type: "invalid" } }) });
  docs.push({ file: JSON.stringify({ provider: value }) });
}
(async () => {
  const good = { file: '{"provider":{"type":"api_key","key":"replacement"}}' };
  for (const d of docs) {
    for (const guards of [undefined, [], ["early"], [null, "late"]]) {
      await series([{ disk: d, guards }, { disk: good }, { disk: { failure: "later" }, guards: [] }]);
    }
  }
  fs.writeFileSync(path.join(out, "PiReadonlyObservations.lean"), lines.join("\n") + "\n");
  console.log(count + " readonly loader/list observations including projected cache state and disk reads");
})().catch((e) => {
  console.error(e);
  process.exitCode = 1;
});
