// Original FileAuthStorageBackend.withLockAsync and AuthStorage reload callback.
// Only acquisition, revision and scheduled faults are supplied by the fixture.
const fs = require("node:fs"),
  path = require("node:path"),
  assert = require("node:assert/strict");
const [compiler, pi, out] = process.argv.slice(2);
const fixture = require("./source-fixture.cjs")(compiler, pi);
const { ts, only } = require("../lemmascript-catalog/source.cjs")(compiler);
const file = fixture.file("coding-agent/src/core/auth-storage.ts");
const owner = (name) => only(file, (n) => ts.isClassDeclaration(n) && n.name?.text === name);
const text = fixture.file("coding-agent/src/utils/text.ts");
const stripBom = fixture.load(fixture.declarations(text, ["splitBom", "stripBom"]), "stripBom");
const writeOptions = fixture.load(
  fixture.declarations(file, ["AUTH_FILE_WRITE_OPTIONS"]),
  "AUTH_FILE_WRITE_OPTIONS",
);
const q = JSON.stringify;
function rows(value) {
  return (
    "[" +
    Object.entries(value)
      .map(([k, v]) => "(" + q(k) + "," + q(v.type) + ")")
      .join(",") +
    "]"
  );
}
const lines = [
  "import PiSharedLock",
  "open HarnessSecurity.CredentialListIR HarnessSecurity.PiShared",
  "private def observed : Winner Rows → Rows × Option String | .returned data => (data,none) | .failed m => ([],some m)",
];
let count = 0;
async function run(dir, bad, releaseError, contents) {
  const auth = path.join(dir, "auth.json");
  if (contents !== undefined) fs.writeFileSync(auth, contents);
  const initial = { prior: { type: "oauth", access: "old" } };
  const err = new Error("scheduled fault");
  let gates = 0,
    releases = 0,
    compromise;
  function fault(name) {
    if (bad === name) throw err;
  }
  const signal = {
    throwIfAborted() {
      const i = gates++;
      if (i === 2 && bad === "integrity 2") compromise(err);
      fault("signal " + i);
    },
  };
  const File = fixture.methods(
    owner("FileAuthStorageBackend"),
    ["ensureParentDir", "ensureFileExists", "withLockAsync"],
    {
      dirname: path.dirname,
      existsSync: fs.existsSync,
      mkdirSync: fs.mkdirSync,
      writeFileSync: fs.writeFileSync,
      readFileSync: (...args) => {
        fault("read");
        return fs.readFileSync(...args);
      },
      AUTH_FILE_WRITE_OPTIONS: writeOptions,
    },
  );
  const backend = new File();
  backend.authPath = auth;
  for (const [method, stage] of [
    ["ensureParentDir", "parent"],
    ["ensureFileExists", "file"],
  ])
    backend[method] = function () {
      fault(stage);
      return File.prototype[method].call(this);
    };
  backend.acquireLockAsync = async (received, cb) => {
    assert.equal(received, signal);
    fault("acquire");
    compromise = cb;
    if (bad === "integrity 0") cb(err);
    return async () => {
      releases++;
      if (releaseError) throw new Error("release failed");
    };
  };
  const Store = fixture.methods(
    owner("AuthStorage"),
    ["reloadFromStorageAsync", "updateReadState", "parseStorageData"],
    {
      stripBom,
      getFileRevision: () => {
        if (bad === "integrity 1") compromise(err);
        return "current";
      },
    },
  );
  const store = new Store();
  store.authPath = auth;
  store.storage = backend;
  store.readState = { data: initial, revision: "prior" };
  let returned, error;
  try {
    returned = await store.reloadFromStorageAsync({ signal });
  } catch (e) {
    error = String(e);
  }
  assert.ok(releases <= 1);
  if (fs.existsSync(auth)) assert.equal(fs.readFileSync(auth, "utf-8"), contents ?? "{}");
  let content;
  try {
    content =
      contents === undefined || contents === "" ? ".empty" : ".parsed " + rows(JSON.parse(stripBom(contents)));
  } catch (e) {
    content = ".invalid " + q(String(e));
  }
  const cause = bad
    ? "(fun gate => if gate == ." + bad + ' then some "Error: scheduled fault" else none)'
    : "(fun _ => none)";
  const name = "lockRun" + count++;
  lines.push(
    "private def " +
      name +
      " := backend (⟨" +
      rows(initial) +
      ', some "prior"⟩ : Cache Rows) [] (some "current") (' +
      content +
      ") " +
      cause,
  );
  lines.push(
    "#guard (" +
      name +
      ".cache.data, " +
      name +
      ".cache.revision, " +
      name +
      ".released, observed " +
      name +
      ".winner) == (" +
      rows(store.readState.data) +
      ", some " +
      q(store.readState.revision) +
      ", " +
      Boolean(releases) +
      ", (" +
      (error ? "[],some " + q(error) : rows(returned) + ",none") +
      "))",
  );
}
(async () => {
  const dir = fs.mkdtempSync(path.join(out, "shared-lock-"));
  try {
    const valid = '\uFEFF{"z":{"type":"api_key","key":"fixture"}}';
    for (const point of [
      null,
      "signal 0",
      "parent",
      "file",
      "acquire",
      "integrity 0",
      "signal 1",
      "read",
      "integrity 1",
      "signal 2",
      "integrity 2",
    ])
      for (const release of [false, true])
        await run(fs.mkdtempSync(path.join(dir, "case-")), point, release, valid);
    for (const content of [undefined, "", "{"])
      for (const release of [false, true])
        await run(fs.mkdtempSync(path.join(dir, "case-")), null, release, content);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
  fs.writeFileSync(path.join(out, "PiSharedLockObservations.lean"), lines.join("\n") + "\n");
  console.log(count + " file-backend reload outcomes, cache revisions and release observations");
})().catch((e) => {
  console.error(e);
  process.exitCode = 1;
});
