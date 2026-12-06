// Exercise the pinned async methods with an explicitly scheduled in-memory
// lock backend. Native promises, AbortController and Pi's abort helper run normally.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const [compiler, pi, out] = process.argv.slice(2);
const fixture = require("./source-fixture.cjs")(compiler, pi);
const { ts, only } = require("../lemmascript-catalog/source.cjs")(compiler);
const owner = only(
  fixture.file("coding-agent/src/core/auth-storage.ts"),
  (n) => ts.isClassDeclaration(n) && n.name?.text === "AuthStorage",
);
const abortFile = fixture.file("coding-agent/src/utils/abort.ts"),
  textFile = fixture.file("coding-agent/src/utils/text.ts");
const raceWithAbortSignal = fixture.load(
  fixture.declarations(abortFile, ["abortReason", "raceWithAbortSignal"]),
  "raceWithAbortSignal",
);
const stripBom = fixture.load(fixture.declarations(textFile, ["splitBom", "stripBom"]), "stripBom");
const q = JSON.stringify;
const some = (s) => (s === undefined ? "none" : "(some " + q(s) + ")");
const array = (xs) => "[" + xs.join(",") + "]";
const pair = (k, v) => "(" + q(k) + "," + q(v) + ")";
const rows = (data) => array(Object.entries(data).map(([k, v]) => pair(k, v.type)));
const cache = (state) => "⟨" + rows(state.data) + "," + some(state.revision) + "⟩";
const nextTick = () => new Promise((resolve) => setImmediate(resolve));
const lines = [
  "import PiShared",
  "open HarnessSecurity.CredentialListIR HarnessSecurity.PiShared",
  "private def okPublic (result : Except String Rows) : Option Rows := result.toOption",
  "private def errPublic (result : Except String Rows) : Option String := match result with | .error e => some e | _ => none",
];
let serial = 0,
  checks = 0;
function def(type, term) {
  const n = "sharedCase" + serial++;
  lines.push("private def " + n + " : " + type + " := " + term);
  return n;
}
function check(test) {
  lines.push("#guard " + test);
  checks++;
}
const sample = () => ({
  z: { type: "oauth", access: "synthetic", refresh: "fixture", expires: 1 },
  alpha: { type: "api_key", key: "example" },
});
class Scenario {
  constructor(file, rev) {
    this.file = file;
    this.revision = rev;
    this.ops = [];
    this.ticket = 0;
    this.control = def("Control", "{}");
    const Store = fixture.methods(
      owner,
      ["list", "readLatestData", "reloadFromStorageAsync", "parseStorageData", "updateReadState"],
      { stripBom, raceWithAbortSignal, getFileRevision: () => this.revision },
    );
    this.store = new Store();
    this.store.authPath = file ? "auth.json" : undefined;
    this.store.readState = { data: { cached: { type: "api_key", key: "initial" } }, revision: "old" };
    this.store.storage = {
      withLockAsync: (cb, options) =>
        new Promise((resolve, reject) => {
          this.ops.push({ cb, signal: options?.signal, resolve, reject });
        }),
    };
  }
  state() {
    const active = this.store.readState.reload;
    const id = active ? this.ops.findIndex((o) => o.ref === active) : undefined;
    if (active) assert.ok(id >= 0);
    check(this.control + ".active == " + some(id));
    for (const [i, o] of this.ops.entries())
      if (o.ref) check("readerCount " + this.control + " " + i + " == " + o.ref.readers);
  }
  open(mode) {
    const controller = mode === "none" ? undefined : new AbortController();
    if (mode === "early") controller.abort(new Error("early"));
    const start = this.ops.length,
      initial = rows(this.store.readState.data),
      rev = this.store.readState.revision;
    const call = { controller, initial };
    const options = controller ? { signal: controller.signal } : undefined;
    this.store.list(options).then(
      (value) => {
        call.value = value;
      },
      (e) => {
        call.err = String(e);
      },
    );
    const r =
      "⟨" +
      this.file +
      "," +
      some(this.revision) +
      "," +
      Boolean(controller) +
      "," +
      some(mode === "early" ? "Error: early" : undefined) +
      "⟩";
    const a = def("Control × Route", "admit " + this.control + " " + some(rev) + " " + r);
    this.control = a + ".1";
    call.route = a + ".2";
    const active = this.store.readState.reload;
    let route;
    if (mode === "early") route = '.rejected "Error: early"';
    else if (!this.file) {
      call.op = start;
      route = ".single " + start;
    } else if (this.revision !== undefined && this.revision === rev) route = ".cached";
    else {
      const id = this.ops.findIndex((o) => o.signal === active.controller.signal);
      assert.ok(id >= 0);
      this.ops[id].ref = active;
      call.op = id;
      call.ticket = this.ticket++;
      route = ".shared " + id + " " + call.ticket + " " + (this.ops.length > start);
    }
    check(call.route + " == " + route);
    this.state();
    return call;
  }
  async callback(id, content, revision) {
    const op = this.ops[id],
      before = cache(this.store.readState);
    this.revision = revision;
    let returned, error;
    try {
      returned = (await op.cb(content)).result;
    } catch (e) {
      error = String(e);
      op.exception = e;
    }
    let input;
    if (content === undefined || content === "") input = ".empty";
    else {
      try {
        input = ".parsed " + rows(JSON.parse(stripBom(content)));
      } catch (e) {
        input = ".invalid " + q(String(e));
      }
    }
    const name = def(
      "Cache Rows × Except String Rows",
      "locked " + before + " [] " + this.file + " " + some(revision) + " (" + input + ")",
    );
    check(name + ".1.data == " + rows(this.store.readState.data));
    check(name + ".1.revision == " + some(this.store.readState.revision));
    check("okPublic " + name + ".2 == " + (error ? "none" : "some " + rows(returned)));
    check("errPublic " + name + ".2 == " + some(error));
    op.returned = returned;
    op.error = error;
  }
  async settle(id, success, reason) {
    const op = this.ops[id];
    if (success) op.resolve(op.returned);
    else op.reject(reason instanceof Error ? reason : new Error(reason));
    if (op.ref) this.control = def("Control", "settle " + this.control + " " + id + " " + success);
    await nextTick();
  }
  async done(call, winner, catchData, postError) {
    await nextTick();
    assert.ok(call.value || call.err, "scheduled call must have settled");
    if (call.ticket !== undefined) {
      const step = def("Control × Option Nat", "leave " + this.control + " " + call.ticket);
      this.control = step + ".1";
      const op = this.ops[call.op],
        newlyAborted = op.ref.controller.signal.aborted && !op.accountedAbort;
      if (newlyAborted) op.accountedAbort = true;
      check(step + ".2 == " + some(newlyAborted ? call.op : undefined));
    }
    // The indexed winner function exposes only the operation the pending call joined.
    const table =
      call.op === undefined
        ? '(fun _ => .failed "unused")'
        : "(fun id => if id = " + call.op + " then " + winner + ' else .failed "wrong operation")';
    const result =
      "(listed id " +
      call.route +
      " " +
      Boolean(call.controller) +
      " " +
      call.initial +
      " " +
      rows(catchData) +
      " " +
      table +
      " " +
      some(postError) +
      ").outcome";
    const observed = call.err
      ? ".rejected " + q(call.err)
      : ".fulfilled " + array(call.value.map((r) => array(Object.entries(r).map(([k, v]) => pair(k, v)))));
    check(result + " == " + observed);
  }
}
async function grouped() {
  const s = new Scenario(true, "changed");
  const first = s.open("signal"),
    second = s.open("signal");
  first.controller.abort(new Error("one"));
  await s.done(first, '.failed "Error: one"', {}, undefined);
  s.state();
  second.controller.abort(new Error("two"));
  await s.done(second, '.failed "Error: two"', {}, undefined);
  s.state();
  const replacement = s.open("none");
  await s.settle(0, false, "retired");
  s.state();
  await s.callback(1, "\uFEFF" + JSON.stringify(sample()), "new");
  await s.settle(1, true);
  await s.done(replacement, ".returned " + rows(sample()), {}, undefined);
  s.state();
  const hit = s.open("signal");
  await s.done(hit, '.failed "unused"', {}, undefined);
  s.state();
  const late = s.open("signal");
  late.controller.abort(new Error("after cache hit"));
  await s.done(late, '.failed "unused"', {}, "Error: after cache hit");
  s.state();
}
async function fallback(file, update) {
  const s = new Scenario(file, undefined);
  const a = s.open("none"),
    b = s.open("signal");
  if (update) await s.callback(a.op, JSON.stringify(sample()), "v3");
  const current = s.store.readState.data;
  await s.settle(a.op, false, "lock failed");
  if (a.op !== b.op) await s.settle(b.op, false, "lock failed");
  await s.done(a, '.failed "Error: lock failed"', current, undefined);
  await s.done(b, '.failed "Error: lock failed"', current, undefined);
  s.state();
}
async function single(file, content) {
  const s = new Scenario(file, "changed"),
    early = s.open("early");
  await s.done(early, '.failed "unused"', {}, undefined);
  s.state();
  const a = s.open("signal");
  await s.callback(a.op, content, "published");
  const op = s.ops[a.op];
  if (op.error !== undefined) {
    await s.settle(a.op, false, op.exception);
    await s.done(a, ".failed " + q(op.error), {}, undefined);
  } else {
    await s.settle(a.op, true);
    await s.done(a, ".returned " + rows(op.returned), {}, undefined);
  }
  s.state();
}
(async () => {
  await grouped();
  for (const file of [false, true]) {
    for (const update of [false, true]) await fallback(file, update);
    for (const content of ["", undefined, "{", JSON.stringify(sample())]) await single(file, content);
  }
  fs.writeFileSync(path.join(out, "PiSharedObservations.lean"), lines.join("\n") + "\n");
  console.log(checks + " observations of shared reloads, list results, cache publication and reader lifetimes");
})().catch((e) => {
  console.error(e);
  process.exitCode = 1;
});
