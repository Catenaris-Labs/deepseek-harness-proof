// Compare public tool visibility and cleanup order against the pinned DSH and Cordis methods.
const fs = require("node:fs"),
  path = require("node:path"),
  assert = require("node:assert/strict");
const [compiler, root, out] = process.argv.slice(2);
const { file, methods, load, declarations } = require("./source-fixture.cjs")(compiler, root);
const { makeFiber } = require("./scope-effect-fixture.cjs")(compiler, root);
const from = (tree, names, env = {}) => load(declarations(tree, names), "({" + names.join(",") + "})", env);
const scope = file("core/scope/src/index.ts"),
  store = file("core/scope/src/store.ts"),
  tools = file("core/tools/src/index.ts");
const { kScope } = from(scope, ["kScope"]);
const scopeAPI = from(scope, ["scopeOf", "scopeChainOf"], { kScope, scopeParents: new WeakMap() });
const storage = from(store, ["ScopedLayers", "NamedEntries", "AnonymousEntries"], scopeAPI);
const { ToolLayer } = from(tools, ["ToolLayer"], storage);
const Tools = methods(tools, ["restrict", "view", "executable"], {
  ...scopeAPI,
  ...from(file("core/tools/src/contracts.ts"), ["RUN_CODE_NAME"]),
});
const lines = [
  "import NestedCallbacks",
  "open HarnessSecurity.NestedCleanup",
  "private def pump (c : Catalog) (es : List Registration) (host join : Option Nat) (reply : Reply) (s : CallState) : CallState :=",
  "  (List.range (es.length + 4)).foldl (fun cur _ => dispatch c es cur (match cur.phase, cur.pending with",
  "    | .waiting, _ => .wait",
  "    | .running, .host id :: _ => if some id = host then reply else .ok",
  "    | .running, .direct id :: _ => if some id = join then reply else .ok",
  "    | _, _ => .ok)) s",
];
let checks = 0,
  serial = 0;
const list = (xs) => "[" + xs.join(",") + "]";
function define(type, value) {
  const name = "obs" + serial++;
  lines.push("private def " + name + " : " + type + " := " + value);
  return name;
}
function guard(expression) {
  lines.push("#guard " + expression);
  checks++;
}
function world() {
  const owners = [],
    tokens = [],
    refs = [],
    installed = [],
    released = [],
    events = [],
    scope = {};
  const fibers = [makeFiber(), makeFiber()];
  let current;
  const layers = new storage.ScopedLayers(
    (s) => {
      const layer = new ToolLayer(s),
        append = layer.restrictions.append.bind(layer.restrictions);
      layer.restrictions.append = (value) => {
        const id = current,
          undo = append(value);
        return () => {
          released.push(id);
          return undo();
        };
      };
      return layer;
    },
    () => {},
  );
  const contexts = fibers.map((f) => ({ [kScope]: scope, effect: f.effect.bind(f) }));
  const services = contexts.map((ctx) => Object.assign(new Tools(), { ctx, layers }));
  function push(owner, leaf) {
    const id = owners.length;
    owners.push(owner);
    tokens.push(leaf ? "some " + id : "none");
    events.push(".push " + id);
    return id;
  }
  function mask(owner) {
    const id = push(owner, true),
      name = "tool" + id;
    layers.global.tools.insert(name, { definition: { name } });
    current = id;
    refs[id] = services[owner].restrict({ deny: [name] });
    installed.push(id);
    return id;
  }
  function group(owner, body) {
    const id = push(owner, false);
    refs[id] = fibers[owner].effect(() => body(id));
    return id;
  }
  function collect(parent, kind, id, fn) {
    events.push(".collect " + parent + " (." + kind + " " + id + ")");
    return fn;
  }
  function snapshot() {
    for (const id of installed) assert.equal(services[0].executable("tool" + id, scope), undefined);
    const fn = (xs, otherwise) =>
      "(fun id => match id with " +
      xs.map((x, i) => "| " + i + " => " + x).join(" ") +
      " | _ => " +
      otherwise +
      ")";
    const c = define("Catalog", "⟨" + fn(owners, 0) + "," + fn(tokens, "none") + "⟩");
    const es = define("List Registration", list(events));
    fibers.forEach((f, i) => {
      const actual = Array.from(f._disposables, (x) => refs.indexOf(x));
      assert.ok(actual.every((x) => x >= 0));
      guard("roots " + c + " " + i + " (" + es + ".map tableEvent) == " + list(actual));
    });
    return { c, es };
  }
  function compare(s, status) {
    guard(s + ".released.reverse == " + list(released));
    guard(s + ".phase == ." + status);
    for (const id of installed) {
      const visible = Boolean(services[0].executable("tool" + id, scope));
      guard(s + ".released.contains " + id + " == " + visible);
    }
  }
  return { refs, mask, group, collect, snapshot, compare, released };
}
function pump(w, root, spent = [], host = "none", join = "none", reply = "ok") {
  const { c, es } = w.snapshot(),
    run = (s) =>
      define("CallState", "pump " + c + " " + es + " " + host + " " + join + " ." + reply + " (" + s + ")");
  return {
    state: run("startAt " + root + " " + list(spent)),
    resume: (s, result) => run("dispatch " + c + " " + es + " " + s + " ." + result),
  };
}
function deferred() {
  let resolve, reject;
  const promise = new Promise((a, b) => {
    resolve = a;
    reject = b;
  });
  return { promise, resolve, reject };
}
const turn = () => new Promise((resolve) => setImmediate(resolve));
async function ordinary(owner, kind, mode) {
  const w = world(),
    unrelated = w.mask(0),
    a = w.mask(owner),
    b = w.mask(0);
  const get = async (id) => ({ value: kind === "awaited" ? await w.refs[id] : w.refs[id] });
  const av = (await get(a)).value,
    bv = (await get(b)).value;
  const child = w.group(0, (p) => w.collect(p, kind, a, av)),
    gate = deferred();
  const cb = () => {
    if (mode === "throw") throw new Error("fixture");
    if (mode === "pause") return gate.promise;
  };
  const root = w.group(0, (p) =>
    (function* () {
      yield w.collect(p, "direct", child, w.refs[child]);
      yield w.collect(p, "host", 0, cb);
      yield w.collect(p, kind, b, bv);
      return w.collect(p, kind, b, bv);
    })(),
  );
  const out = pump(w, root, [], "(some 0)", "none", mode === "throw" ? "fail" : mode === "pause" ? "wait" : "ok");
  let outcome;
  try {
    outcome = Promise.resolve(w.refs[root]()).then(
      () => true,
      () => false,
    );
  } catch {
    outcome = Promise.resolve(false);
  }
  if (mode === "pause") {
    await turn();
    assert.deepEqual(w.released, [b]);
    w.compare(out.state, "waiting");
    gate.resolve();
    assert.equal(await outcome, true);
    w.compare(out.resume(out.state, "ok"), "running");
  } else {
    const ok = await outcome;
    assert.equal(ok, mode !== "throw");
    w.compare(out.state, ok ? "running" : "failed");
  }
  const before = w.released.slice();
  await w.refs[root]();
  assert.deepEqual(w.released, before);
  assert.ok(!before.includes(unrelated));
}
async function inFlight(alias, reject) {
  const w = world(),
    leaf = w.mask(0),
    gate = deferred();
  const child = w.group(1, (p) => w.collect(p, "host", 0, () => gate.promise));
  const fn = alias ? await w.refs[child] : w.refs[child];
  const root = w.group(0, (p) =>
    (function* () {
      yield w.collect(p, "direct", leaf, w.refs[leaf]);
      return w.collect(p, alias ? "awaited" : "direct", child, fn);
    })(),
  );
  const busy = Promise.resolve(w.refs[child]()).then(
    () => true,
    () => false,
  );
  const out = pump(w, root, [child], "none", "(some " + child + ")", "wait");
  let settled = false;
  const outer = Promise.resolve(w.refs[root]()).then(
    () => {
      settled = true;
      return true;
    },
    () => {
      settled = true;
      return false;
    },
  );
  await turn();
  assert.equal(settled, alias);
  w.compare(out.state, settled ? "running" : "waiting");
  if (reject) gate.reject(new Error("fixture"));
  else gate.resolve();
  const ok = await outer;
  assert.equal(await busy, !reject);
  assert.equal(ok, alias || !reject);
  w.compare(alias ? out.state : out.resume(out.state, ok ? "ok" : "fail"), ok ? "running" : "failed");
}
async function nestedSetup(asyncGen) {
  const w = world();
  w.mask(1);
  const root = w.group(0, (p) => {
    const id = w.mask(0);
    if (!asyncGen) return w.collect(p, "direct", id, w.refs[id]);
    // The async generator assimilates the thenable before Cordis sees its value.
    return (async function* () {
      yield w.collect(p, "awaited", id, w.refs[id]);
    })();
  });
  await w.refs[root];
  const out = pump(w, root);
  await w.refs[root]();
  w.compare(out.state, "running");
}
async function shapes() {
  const f = makeFiber();
  const { isObject } = from(file("../vendor/cordis/src/utils.ts"), ["isObject"]);
  for (const kind of [
    "callable",
    "null",
    "undefined",
    "number",
    "object",
    "mixedPromise",
    "mixedIterable",
    "asyncIterator",
  ]) {
    let actual = "empty";
    const iter = () => {
      actual = "iterator";
      return [][Symbol.iterator]();
    };
    const asyncIter = () => {
      actual = "asyncIterator";
      return (async function* () {})();
    };
    const then = () => {
      actual = "promise";
    };
    const value = {
      callable: Object.assign(() => {}, { then }),
      null: null,
      undefined: undefined,
      number: 3,
      object: {},
      mixedPromise: { then, [Symbol.iterator]: iter, [Symbol.asyncIterator]: asyncIter },
      mixedIterable: { [Symbol.iterator]: iter, [Symbol.asyncIterator]: asyncIter },
      asyncIterator: { [Symbol.asyncIterator]: asyncIter },
    }[kind];
    try {
      await f._execute({
        epoch: true,
        execute: () => value,
        collect: () => {
          actual = "callback";
        },
        getOuterStack: () => [],
      });
    } catch (error) {
      assert.match(String(error), /Invalid effect/);
      actual = "invalid";
    }
    const obj = Object(value);
    const flags = [
      typeof value === "function",
      value == null,
      Boolean(isObject(value)),
      "then" in obj,
      Symbol.iterator in obj,
      Symbol.asyncIterator in obj,
    ];
    guard("Pure.nestedShape " + flags.join(" ") + " == " + JSON.stringify(actual));
  }
}
(async () => {
  await shapes();
  for (const who of [0, 1])
    for (const kind of ["direct", "awaited"])
      for (const mode of ["ok", "throw", "pause"]) await ordinary(who, kind, mode);
  for (const alias of [false, true]) for (const reject of [false, true]) await inFlight(alias, reject);
  for (const gen of [false, true]) await nestedSetup(gen);
  fs.writeFileSync(path.join(out, "NestedCleanupObservations.lean"), lines.join("\n") + "\n");
  console.log(checks + " nested cleanup source comparisons");
})().catch((error) => {
  console.error(error);
  process.exitCode = 1;
});
