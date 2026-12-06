// Observe the actual stat helper, module-local cache object identity and synchronous reload.
const fs = require("node:fs"),
  path = require("node:path"),
  assert = require("node:assert/strict");
const [compiler, pi, out] = process.argv.slice(2);
const fx = require("./source-fixture.cjs")(compiler, pi);
const sources = fx.file("coding-agent/src/core/auth-storage.ts"),
  platform = fx.file("coding-agent/src/utils/paths.ts");
const text = fx.file("coding-agent/src/utils/text.ts");
const stripBom = fx.load(fx.declarations(text, ["splitBom", "stripBom"]), "stripBom");
const helper = fx.declarations(platform, ["getFileRevision"]);
const authClass = fx.declarations(sources, ["AuthStorage"]);
const q = JSON.stringify,
  some = (x) => (x === undefined ? "none" : "(some " + q(x) + ")");
const fields = ["dev", "ino", "size", "mtimeNs", "ctimeNs"];
const stats = (...vs) => Object.fromEntries(fields.map((field, i) => [field, BigInt(vs[i])]));
const optStat = (s) => (s === undefined ? "none" : "(some ⟨" + fields.map((k) => String(s[k])).join(",") + "⟩)");
const list = (items) => "[" + items.join(",") + "]";
const rows = (data) => list(Object.entries(data).map(([k, v]) => "(" + q(k) + "," + q(v.type) + ")"));
const value = (k) => JSON.stringify({ [k]: { type: "api_key", key: "synthetic" } });
const lines = [
  "import PiRevision",
  "open HarnessSecurity HarnessSecurity.CredentialListIR HarnessSecurity.PiRevision",
  "private def blank (_ : Cell) : Saved Rows := ⟨[],none⟩",
];
let checks = 0,
  serial = 0;
function check(s) {
  lines.push("#guard " + s);
  checks++;
}
function define(type, term) {
  const id = "revisionCase" + serial++;
  lines.push("private def " + id + " : " + type + " := " + term);
  return id;
}
const a = stats(1, 20, 30, 40, 50),
  b = stats(1, 20, 31, 40, 50),
  c = stats(0, 0, 0, -1, -2);
function input(content) {
  if (!content) return ".empty";
  try {
    return ".parsed " + rows(JSON.parse(stripBom(content)));
  } catch (e) {
    return ".invalid " + q(String(e));
  }
}
function observeHistory() {
  let reg = define("Registry", "{}"),
    cells = "blank";
  const history = [];
  return function (p, seen, held, store, called) {
    const step = define(
      "Construction Rows",
      "construct " + reg + " " + cells + " [] " + q(p) + " " + optStat(seen) + " " + held,
    );
    reg = step + ".registry";
    const prior = cells;
    cells = define(
      "Cell → Saved Rows",
      "fun ref => if ref = " + step + ".id then " + step + ".cache else " + prior + " ref",
    );
    check(step + ".didReload == " + called);
    for (const earlier of history)
      check("(" + step + ".id == " + earlier.step + ".id) == " + (earlier.store.readState === store.readState));
    history.push({ store, step });
    for (const previous of history) {
      check("(" + cells + " " + previous.step + ".id).data == " + rows(previous.store.readState.data));
      check(
        "revision (" + cells + " " + previous.step + ".id).stat == " + some(previous.store.readState.revision),
      );
    }
  };
}
function simulated(requests) {
  let current, samples, called, invoked;
  const getFileRevision = fx.load(helper, "getFileRevision", {
    statSync: (p, opts) => {
      assert.equal(p, current.p);
      assert.deepEqual(opts, { bigint: true });
      const sample = samples.shift();
      assert.ok(sample, "unexpected stat call");
      if (!sample.data) throw new Error("stat unavailable");
      return sample.data;
    },
  });
  const Auth = fx.load("let sharedAuthFileReadState;\n" + authClass, "AuthStorage", { stripBom, getFileRevision });
  const observe = observeHistory();
  for (const request of requests) {
    current = request;
    called = false;
    invoked = false;
    samples = [{ data: request.seen }, { data: request.atRead }];
    const backend = {
      withLock(fn) {
        assert.equal(called, false);
        called = true;
        if (request.failure === "acquire") throw new Error("acquisition failed");
        invoked = true;
        const outcome = fn(request.content);
        assert.deepEqual(outcome, { result: undefined });
        if (request.failure === "release") throw new Error("release failed");
        return outcome.result;
      },
    };
    const store = request.p ? new Auth(backend, request.p) : Auth.fromStorage(backend);
    const held = request.failure
      ? ".failed"
      : "(.returned " + optStat(request.atRead) + " (" + input(request.content) + "))";
    assert.equal(2 - samples.length, request.p ? 1 + Number(invoked) : 0);
    observe(request.p, request.seen, held, store, called);
  }
}
function req(p, seen, atRead, content, failure) {
  return { p, seen, atRead, content, failure };
}
simulated([
  req("", a, b, value("memory")),
  req("A", a, b, value("first")),
  req("A", b, c, value("unused")),
  req("B", b, b, value("isolated")),
  req("B", b, b, value("different")),
  req("A", a, c, value("discarded"), "release"),
  req("A", undefined, c, "{"),
  req("A", undefined, undefined, undefined),
  req("A", undefined, a, "\uFEFF" + value("changed")),
  req("", undefined, c, value("ignored"), "acquire"),
  req("A", a, b, ""),
]);
simulated([
  req("B", undefined, a, value("B")),
  req("A", a, a, value("A")),
  req("B", a, b, "{"),
  req("A", a, b, value("A2")),
  req("B", c, c, value("after"), "acquire"),
  req("B", c, c, ""),
]);
const fake = fx.load(helper, "getFileRevision", {
  statSync: (p, opts) => {
    assert.deepEqual(opts, { bigint: true });
    if (p === undefined) throw "failure";
    return p;
  },
});
const nums = [0n, 1n, -1n, 9n, 10n, -10n, 9007199254740993n, -9007199254740993n, 2n ** 127n, -(2n ** 130n)];
for (const field of fields)
  for (const n of nums) {
    const meta = { ...a, [field]: n };
    check("revision " + optStat(meta) + " == " + some(fake(meta)));
  }
check("revision none == " + some(fake(undefined)));
// Run the public factory on disposable files with the pinned lock implementation.
function fileConstructors(dir) {
  const url = require("node:url");
  const normalizePath = fx.load(
    fx.declarations(platform, ["normalizeWindowsShellPath", "normalizePath"]),
    "normalizePath",
    {
      homedir: require("node:os").homedir,
      join: path.join,
      fileURLToPath: url.fileURLToPath,
    },
  );
  const primary = path.join(dir, "profile", "auth.json"),
    secondary = path.join(dir, "other.json");
  let samples = [],
    reads = [];
  const getFileRevision = fx.load(helper, "getFileRevision", {
    statSync: (file, options) => {
      try {
        const metadata = fs.statSync(file, options);
        samples.push(metadata);
        return metadata;
      } catch (error) {
        samples.push(undefined);
        throw error;
      }
    },
  });
  const code = fx.declarations(sources, [
    "AUTH_FILE_WRITE_OPTIONS",
    "getRetryableLockErrorCode",
    "FileAuthStorageBackend",
  ]);
  const lockfile = require(require("./pi-lock-dependency.cjs")(pi));
  const backend = fx.load(code, "FileAuthStorageBackend", {
    normalizePath,
    lockfile,
    dirname: path.dirname,
    existsSync: fs.existsSync,
    mkdirSync: fs.mkdirSync,
    writeFileSync: fs.writeFileSync,
    readFileSync: (...args) => {
      const content = fs.readFileSync(...args);
      reads.push(content);
      return content;
    },
  });
  const Store = fx.load("let sharedAuthFileReadState;\n" + authClass, "AuthStorage", {
    FileAuthStorageBackend: backend,
    stripBom,
    getFileRevision,
    normalizePath,
    join: path.join,
    getAgentDir: () => path.dirname(primary),
  });
  const observe = observeHistory();
  function open(arg, expected, expectRead) {
    samples = [];
    reads = [];
    const store = arg === undefined ? Store.create() : Store.create(arg);
    assert.equal(store.authPath, expected);
    assert.equal(reads.length, Number(expectRead));
    assert.equal(samples.length, 1 + reads.length);
    const held = "(.returned " + optStat(samples[1]) + " (" + input(reads[0]) + "))";
    observe(expected, samples[0], held, store, expectRead);
  }
  open(undefined, primary, true);
  open(url.pathToFileURL(primary).href, primary, false);
  fs.writeFileSync(primary, value("firstProvider"));
  open(primary, primary, true);
  fs.writeFileSync(secondary, value("privateProvider"));
  open(secondary, secondary, true);
  open(secondary, secondary, true);
  fs.writeFileSync(primary, "{");
  open(primary, primary, true);
  fs.writeFileSync(primary, value("updatedProvider"));
  open(undefined, primary, true);
  open(primary, primary, false);
}
const dir = fs.mkdtempSync(path.join(out, "rev-"));
try {
  fileConstructors(dir);
  const native = fx.load(helper, "getFileRevision", { statSync: fs.statSync });
  const name = path.join(dir, "sample");
  check("revision none == " + some(native(name)));
  fs.writeFileSync(name, "sample");
  for (const p of [name, dir]) {
    const metadata = fs.statSync(p, { bigint: true });
    check("revision " + optStat(metadata) + " == " + some(native(p)));
  }
} finally {
  fs.rmSync(dir, { recursive: true, force: true });
}
fs.writeFileSync(path.join(out, "PiRevisionObservations.lean"), lines.join("\n") + "\n");
console.log(checks + " stat, constructor, synchronous reload and cache identity observations");
