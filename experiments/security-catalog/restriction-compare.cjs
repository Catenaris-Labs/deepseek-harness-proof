// Run the pinned public restriction and lookup methods. The host supplies the
// live fiber identities and initial registrations; Cordis owns the disposers.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const [compiler, root, out] = process.argv.slice(2);
const { file, methods, load, declarations } = require("./source-fixture.cjs")(compiler, root);
const tool = file("core/tools/src/index.ts"),
  store = file("core/scope/src/store.ts"),
  scopes = file("core/scope/src/index.ts");
function from(tree, names, env = {}) {
  return load(declarations(tree, names), "({" + names.join(",") + "})", env);
}
const { kScope } = from(scopes, ["kScope"]);
const scope = from(scopes, ["scopeOf", "scopeChainOf", "scopeParentOf", "linkScopeParent", "bindScopeParent"], {
  kScope,
  scopeParents: new WeakMap(),
});
const { NamedEntries, AnonymousEntries, ScopedLayers } = from(
  store,
  ["NamedEntries", "AnonymousEntries", "ScopedLayers"],
  scope,
);
const { ToolLayer } = from(tool, ["ToolLayer"], { NamedEntries, AnonymousEntries });
const Tools = methods(tool, ["restrict", "view", "executable", "resolve"], {
  ...scope,
  ...from(file("core/tools/src/contracts.ts"), ["RUN_CODE_NAME"]),
});
const layers = new ScopedLayers(
  (s) => new ToolLayer(s),
  () => {},
);
const tools = Object.assign(new Tools(), { layers });
const keys = [undefined, {}, {}, {}];
scope.bindScopeParent(keys[2], keys[1]);
const parent = [[], [], [1], []];
const { makeFiber, FiberState } = require("./scope-effect-fixture.cjs")(compiler, root);
const fibers = keys.map(() => makeFiber());
const contexts = keys.map((key, i) => ({ [kScope]: key, effect: fibers[i].effect.bind(fibers[i]) }));
const regs = [
  { read: [1, false], write: [2, false], shell: [3, false] },
  { local: [4, false], read: [5, false] },
  { own: [6, false], shell: [7, true] },
  {},
];
for (const [i, entries] of regs.entries())
  for (const [name, [id, conditional]] of Object.entries(entries)) {
    layers.effect(
      contexts[i],
      (layer) =>
        layer.tools.insert(name, { definition: { name, id }, when: conditional ? () => true : undefined }),
      {},
    );
  }
const lines = [
  "import RestrictionHistory",
  "open HarnessSecurity HarnessSecurity.RestrictionHistory",
  "private def held (key : String) (before now : Option (ToolScope.Registration Nat)) (closed : Bool) (reader : Nat) : Option Nat := do",
  "  let old ← before",
  "  let ident (n : Nat) : StepAdmission.Identity := ⟨n,some n⟩",
  "  let c : StepAdmission.Candidate := ⟨key,ident old.definition,old.conditional,some true,false⟩",
  "  let rows ← StepAdmission.resolve false [c]",
  "  let found := StepAdmission.view closed 2 reader (fun _ => now.map (fun r => ident r.definition)) rows",
  "  return (← found.head?).identity.definition",
  "private def live0 : List RestrictionHistory.Binding := []",
];
const q = JSON.stringify;
const list = (xs) => "[" + xs.join(",") + "]";
const strings = (xs) => list(xs.map(q));
const opt = (xs) => (xs === undefined ? "none" : "(some " + strings(xs) + ")");
const scopeId = (i) => (i === 0 ? "none" : "(some " + i + ")");
function entry(i, key) {
  const pair = regs[i][key];
  return pair ? "(some ⟨" + pair.join(",") + "⟩)" : "none";
}
const names = ["read", "write", "shell", "local", "own", "absent"];
let count = 0,
  seq = 0;
const handles = new Map();
function check(term) {
  lines.push("#guard " + term);
  count++;
}
function viewTerm(index, i, key) {
  const ancestors = list(parent[i].map((j) => "(" + j + "," + entry(j, key) + ")"));
  const own = "(" + i + "," + entry(i, key) + ")";
  const args = ["live" + index, q(key), entry(0, key), ancestors, own].join(" ");
  return "(view " + args + " : Option (ToolScope.Registration Nat))";
}
const snapshots = [];
async function acquire() {
  const set = await tools.resolve({ agent: keys[2], signal: new AbortController().signal });
  const snap = { set, index: seq, closed: false };
  snapshots.push(snap);
  return snap;
}
function observe(event) {
  lines.push("private def live" + (seq + 1) + " := step " + seq + " live" + seq + " (" + event + ")");
  seq++;
  for (const i of [1, 2, 3]) {
    const live = "live" + seq;
    check(
      "(filtersAt " +
        live +
        " " +
        i +
        ").length == " +
        [...(layers.peek(keys[i])?.restrictions.values() ?? [])].length,
    );
    for (const key of names) {
      const term = viewTerm(seq, i, key);
      const actual = tools.view(keys[i]).visible.get(key);
      const direct = tools.executable(key, keys[i]);
      check("(" + term + ".map (·.definition)) == " + (actual ? "(some " + actual.id + ")" : "none"));
      check("ToolScope.executable " + term + " == " + (direct ? "(some " + direct.id + ")" : "none"));
    }
  }
  for (const snap of snapshots)
    for (const key of ["write", "shell", "read"])
      for (const reader of [2, 3]) {
        const actual = tools.executable(key, keys[reader], snap.set);
        check(
          "held " +
            q(key) +
            " " +
            viewTerm(snap.index, 2, key) +
            " " +
            viewTerm(seq, 2, key) +
            " " +
            snap.closed +
            " " +
            reader +
            " == " +
            (actual ? "(some " + actual.id + ")" : "none"),
        );
      }
}
function request(i, filter, fail = false) {
  const known = [...new Set([0, ...parent[i]].flatMap((j) => Object.keys(regs[j])))];
  assert.deepEqual([...tools.view(keys[i]).restrictableNames].sort(), [...known].sort());
  const chain = i === 0 ? [] : [...parent[i], i];
  const layerKeys = list(chain.map((j) => "(" + j + "," + strings(Object.keys(regs[j])) + ")"));
  const knownTerm = "(registryNames " + strings(Object.keys(regs[0])) + " " + layerKeys + " " + scopeId(i) + ")";
  for (const key of [...names, "run_code"])
    check(knownTerm + ".contains " + q(key) + " == " + tools.view(keys[i]).restrictableNames.has(key));
  const req =
    "(⟨" + scopeId(i) + ",⟨" + opt(filter.allow) + "," + opt(filter.deny) + "⟩," + knownTerm + "⟩ : Request)";
  tools.ctx = contexts[i];
  let code = "accepted";
  const id = seq;
  fibers[i].state = fail ? FiberState.UNLOADING : FiberState.ACTIVE;
  try {
    handles.set(id, tools.restrict(filter));
  } catch (e) {
    const prefix = e.message;
    if (prefix.includes("requires a scoped context")) code = "scope";
    else if (prefix.includes("is a no-op")) code = "empty";
    else if (prefix.includes("cannot name reserved")) code = "reserved";
    else if (prefix.includes("unknown global tool")) code = "unknown";
    else {
      assert.equal(fail, true);
      assert.equal(prefix, "INACTIVE_EFFECT");
    }
  } finally {
    fibers[i].state = FiberState.ACTIVE;
  }
  check("check " + req + " == " + q(code));
  observe(".request " + req + " " + !fail);
  return id;
}
function dispose(id) {
  assert.ok(handles.has(id));
  handles.get(id)();
  observe(".dispose " + id);
}
async function compare() {
  const first = await acquire();
  request(0, { deny: ["run_code", "missing"] });
  request(1, {});
  request(1, { allow: ["local"] });
  request(2, { deny: ["missing", "run_code"] });
  request(2, { allow: ["own"] });
  request(1, { deny: ["read"] }, true);
  const options = { deny: ["write", "write"] };
  const a = request(1, options);
  options.deny.splice(0, options.deny.length, "read");
  await acquire();
  const b = request(1, { deny: ["write"] });
  const sibling = request(3, { allow: [] });
  const c = request(2, { allow: ["read", "write", "local"], deny: ["read"] });
  dispose(a);
  dispose(a);
  dispose(b);
  dispose(c);
  const again = request(1, { deny: ["write"] });
  dispose(a);
  dispose(again);
  dispose(sibling);
  first.set.dispose();
  first.closed = true;
  await acquire();
  const mask = request(2, { allow: [] });
  request(2, { deny: [] });
  dispose(mask);
  const reserve = request(1, { allow: ["shell"], deny: ["shell"] });
  dispose(reserve);
  fs.writeFileSync(path.join(out, "RestrictionObservations.lean"), lines.join("\n") + "\n");
  console.log(
    count + " restriction validation, ownership, view and executable observations across " + seq + " operations",
  );
}
compare().catch((e) => {
  console.error(e);
  process.exitCode = 1;
});
