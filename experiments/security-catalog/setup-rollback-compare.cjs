const fs = require("node:fs"),
  path = require("node:path"),
  assert = require("node:assert/strict");
const [compiler, root, out] = process.argv.slice(2);
const { ts, only } = require("../lemmascript-catalog/source.cjs")(compiler);
const { file, load, methods, declarations } = require("./source-fixture.cjs")(compiler, root);
const { makeFiber, FiberState } = require("./scope-effect-fixture.cjs")(compiler, root);
const from = (tree, names, env = {}) => load(declarations(tree, names), "({" + names.join(",") + "})", env);
const scope = file("core/scope/src/index.ts"),
  tool = file("core/tools/src/index.ts"),
  store = file("core/scope/src/store.ts");
const { kScope } = from(scope, ["kScope"]),
  api = from(scope, ["scopeOf", "scopeChainOf"], { kScope, scopeParents: new WeakMap() });
const storage = from(store, ["ScopedLayers", "AnonymousEntries", "NamedEntries"], api);
const { ToolLayer } = from(tool, ["ToolLayer"], storage);
const Tools = methods(tool, ["restrict", "view", "executable", "resolve"], {
  ...api,
  ...from(file("core/tools/src/contracts.ts"), ["RUN_CODE_NAME"]),
});
const Events = methods(file("../vendor/cordis/src/events.ts"), ["emit", "_resolve"], {
  Context: { filter: Symbol() },
});
const layersInit = only(tool, (n) => ts.isPropertyDeclaration(n) && n.name?.getText() === "layers").initializer;
const getLayers = load("function make(){return " + layersInit.getText() + "}", "make", {
  ScopedLayers: storage.ScopedLayers,
  ToolLayer,
});
const { applyChildComposition } = from(
  file("subagent/subagent/src/child-agent.ts"),
  ["SUBAGENT_DELEGATION_CONTEXT", "applyChildOverrides", "applyChildComposition"],
  { SubagentError: Error },
);
const { INACTIVE } = from(file("../vendor/cordis/src/fiber.ts"), ["INACTIVE"]);
const coldDriver = require("./cold-rollback-fixture.cjs")(compiler, root);
const keys = ["read", "write"],
  scopes = [{}, {}],
  quote = JSON.stringify,
  list = (xs) => "[" + xs.join(",") + "]";
const known = list(keys.map(quote)),
  filter = (key) => "⟨none,some [" + quote(key) + "]⟩";
const request = (s, key) => "(.request ⟨some " + s + "," + filter(key) + "," + known + "⟩ true)";
const lines = [
  "import ColdRollback",
  "open HarnessSecurity.RestoredRestriction",
  "open HarnessSecurity.SetupRollback HarnessSecurity.RestrictionHistory",
  "private def runFrame : Entry → Frame | .ran s => s | _ => initial []",
  'private def status : Entry → String | .skipped => "skipped" | .rejected => "rejected" | .inactive => "inactive" | .ran s => if s.fault.isSome then "raised" else "ok"',
  "private def visible (f : Frame) (scope : Nat) (k : String) := (view f.live k (some (⟨0,false⟩ : HarnessSecurity.ToolScope.Registration Nat)) [] (scope,none)).isSome",
  'private def ident (key : String) : HarnessSecurity.StepAdmission.Identity := if key = "read" then ⟨1,some 1⟩ else ⟨2,some 2⟩',
  "private def dir : Directory := ⟨fun key => some ⟨ident key,false⟩,fun _ => [],fun _ => (0,none)⟩",
  "private def held (original current : List HarnessSecurity.RestrictionHistory.Binding) (key : String) : Bool :=",
  "  let c : HarnessSecurity.StepAdmission.Candidate := ⟨key,ident key,false,some true,false⟩",
  "  let admitted := (HarnessSecurity.StepAdmission.resolve false (rowsAt dir original [c])).getD []",
  "  !(HarnessSecurity.StepAdmission.view false 0 0 (identityAt dir current) admitted).isEmpty",
];
let seq = 0,
  count = 0,
  runs = 0;
function def(type, term) {
  const n = "v" + seq++;
  lines.push("private def " + n + " : " + type + " := " + term);
  return n;
}
function check(s) {
  lines.push("#guard " + s);
  count++;
}
const reaction = (action = "none", exit = "normal", unload = false) => ({ action, exit, unload });
const term = (ls) => list(ls.map((c) => "⟨" + list(c.events) + "," + c.unload + ",." + c.exit + "⟩"));
// Predetermine listener input on both executed and skipped paths. Initial seed
// masks have tokens zero and one. New masks use the current log position.
function spec(ls) {
  return ls.map((c) => ({
    ...c,
    events:
      c.action === "add"
        ? [request(0, "read")]
        : c.action === "drop"
          ? [".dispose 0"]
          : c.action === "foreign"
            ? [request(1, "write")]
            : [],
  }));
}
async function scenario(startSpec, stopSpec, extra, seed = true, entry = "valid", route = null) {
  runs++;
  const start = spec(startSpec),
    stop = spec(stopSpec);
  const bus = Object.assign(new Events(), { _hooks: Object.create(null) });
  const layers = getLayers.call({ ctx: bus });
  for (const name of keys) layers.global.tools.insert(name, { definition: { name } });
  const errors = [],
    pending = [],
    rejected = [],
    called = [[], []],
    seen = [],
    seenView = [],
    tokenByMask = new WeakMap();
  const fibers = [0, 1, 2].map(() =>
    Object.assign(makeFiber(), {
      provisions: new Set(),
      context: { emit() {} },
      committed: {},
      _runner: { epoch: "active", getOuterStack: () => [] },
    }),
  );
  fibers[0].ctx.reflect = { store: {} };
  fibers[0].ctx.logger = { error: (e) => errors.push(e.message) };
  const contexts = fibers.map((fiber, i) => ({
    [kScope]: scopes[i === 2 ? 1 : 0],
    effect: fiber.effect.bind(fiber),
    systemPrompt: { context() {}, getContextOrder: () => 0 },
  }));
  const services = contexts.map((ctx) => Object.assign(new Tools(), { layers, ctx }));
  contexts.forEach((ctx, i) => {
    ctx.tools = services[i];
  });
  const origCreate = layers.createLayer;
  let next = 0,
    target,
    undoCalls = 0,
    inside = false,
    entryError,
    old;
  layers.createLayer = (s) => {
    const layer = origCreate(s),
      table = layer.restrictions,
      append = table.append.bind(table);
    table.append = (value) => {
      const id = next++;
      tokenByMask.set(value, id);
      const undo = append(value);
      return () => {
        if (id === target) undoCalls++;
        next++;
        undo();
      };
    };
    return layer;
  };
  const install = (i, key) => services[i].restrict({ deny: [key] });
  const history = [];
  if (seed) {
    old = install(1, "write");
    history.push(request(0, "write"));
    install(2, "read");
    history.push(request(1, "read"));
  }
  if (extra) {
    layers.effect(contexts[1], (l) => l.tools.insert("local", { definition: { name: "local" } }), {});
  }
  const ids = () =>
    scopes
      .flatMap((s) => [...(layers.peek(s)?.restrictions.values() ?? [])])
      .map((v) => tokenByMask.get(v))
      .sort((a, b) => a - b);
  const visibility = () => scopes.flatMap((s) => keys.map((k) => Boolean(services[0].executable(k, s))));
  const sampled = [];
  function sample() {
    return {
      ids: ids(),
      visible: visibility(),
      held: fibers[0]._disposables.size ?? [...fibers[0]._disposables].length,
      undos: undoCalls,
      next,
      seen: seen.map((e) => [e[0], e[1].slice()]),
    };
  }
  const acquire = () => services[0].resolve({ agent: scopes[0], signal: new AbortController().signal });
  const earlyStep = await acquire();
  let windowStep;
  let currentNotice = -1;
  // A notification from an independent nested edit still runs through emit.
  // These fixture listeners have no side effects on recursive dispatch.
  const n = Math.max(start.length, stop.length);
  bus._hooks["tools/change"] = Array.from({ length: n + 1 }, (_, idx) => ({
    global: true,
    callback() {
      if (inside) return;
      if (idx === 0) {
        currentNotice++;
        assert.ok(currentNotice < 2);
        seen.push([currentNotice, ids()]);
        seenView.push(visibility());
        if (currentNotice === 0) windowStep = acquire();
        if (currentNotice === 1) sampled.push(layers.peek(scopes[0]) === undefined);
        return;
      }
      const which = currentNotice,
        listeners = which === 0 ? start : stop,
        c = listeners[idx - 1];
      if (!c) return;
      called[which].push(idx - 1);
      inside = true;
      try {
        if (c.action === "add") install(1, "read");
        if (c.action === "foreign") install(2, "write");
        if (c.action === "drop") {
          assert.ok(old);
          old();
        }
        if (c.unload) {
          fibers[0]._setEpoch(INACTIVE);
          pending.push(fibers[0].inertia);
        }
      } finally {
        inside = false;
      }
      if (c.exit === "raised") throw new Error(which === 0 ? "install notice" : "remove notice");
      if (c.exit === "rejectedPromise") {
        const p = Promise.reject(new Error("deferred notice"));
        rejected.push(p.catch(() => {}));
        return p;
      }
    },
  }));
  target = next;
  if (entry === "inactive") fibers[0].uid = null;
  if (entry === "unloading") fibers[0].state = FiberState.UNLOADING;
  const desc = entry === "skipped" ? {} : { toolFilter: { deny: [entry === "invalid" ? "missing" : "read"] } };
  let before, cold;
  // Record the exact synchronous restriction return, before a named preset's
  // outer Promise can allow a captured unload to run.
  const runRestriction = contexts[0].tools.restrict.bind(contexts[0].tools);
  contexts[0].tools.restrict = (arg) => {
    try {
      return runRestriction(arg);
    } finally {
      before = sample();
    }
  };
  function recordResult() {
    before ??= sample();
  }
  function compose(...args) {
    try {
      const pending = applyChildComposition(...args);
      if (pending)
        return pending.then(
          (v) => {
            recordResult();
            return v;
          },
          (e) => {
            entryError = e;
            recordResult();
            throw e;
          },
        );
      recordResult();
      return pending;
    } catch (e) {
      entryError = e;
      recordResult();
      throw e;
    }
  }
  if (route !== null) {
    cold = await coldDriver(contexts[0], compose, entry, route);
    const rows = def(
      "List Row",
      list(
        cold.rows.map(
          (row) =>
            "⟨" + quote(row.type) + ",(Lean.Json.parse " + quote(JSON.stringify(row.data)) + ").toOption.get!⟩",
        ),
      ),
    );
    const trace =
      "coldTrace " +
      rows +
      " " +
      cold.inherited +
      " " +
      list(history.slice().reverse()) +
      " 0 " +
      known +
      " " +
      (entry !== "inactive") +
      " " +
      (entry === "unloading") +
      " " +
      extra +
      " " +
      term(start) +
      " " +
      term(stop);
    check(trace + " == " + list(cold.trace.map(quote)));
    if (entry === "corrupt") {
      assert.deepEqual(cold.trace, []);
      assert.equal(before, undefined);
      return;
    }
    if (entry === "valid" && entryError) assert.equal(cold.result, entryError.message);
  } else {
    try {
      compose(contexts[0], undefined, desc);
    } catch {}
  }
  const sampledSeen = seenView.slice();
  const reported = entryError
    ? entry === "invalid"
      ? "rejected"
      : ["unloading", "inactive"].includes(entry)
        ? "inactive"
        : "raised"
    : entry === "skipped"
      ? "skipped"
      : "ok";
  const tag =
    entryError?.message === "remove notice"
      ? "removing"
      : entryError?.message === "install notice"
        ? "installing"
        : undefined;
  await Promise.all(pending);
  await Promise.all(rejected);
  const h = def("List Event", list(history.reverse())),
    s = def("List Listener", term(start)),
    e = def("List Listener", term(stop));
  const f = entry === "skipped" ? "none" : "(some " + filter(entry === "invalid" ? "missing" : "read") + ")";
  const res = def(
    "Entry",
    "child " +
      h +
      " 0 " +
      known +
      " " +
      f +
      " " +
      (entry !== "inactive") +
      " " +
      (entry === "unloading") +
      " " +
      extra +
      " " +
      s +
      " " +
      e,
  );
  check("status " + res + " == " + quote(reported));
  if (!["ok", "raised"].includes(reported)) {
    assert.equal(seen.length, 0);
    assert.deepEqual(ids(), seed ? [0, 1] : []);
    assert.equal(undoCalls, 0);
    return;
  }
  const t = def("Target", "target " + h + " 0 " + filter("read") + " " + extra);
  const initial = def("Frame", "runFrame " + res),
    final = def("Frame", "drain " + t + " (notice " + e + ") " + initial);
  function compare(f, actual) {
    check("(" + f + ".live.map (·.token)) == " + list(actual.ids));
    check(f + ".next == " + actual.next);
    check(f + ".undos == " + actual.undos);
    check(f + ".owned == " + Boolean(actual.held));
    check(
      "(" +
        f +
        ".seen.map (fun p => (p.1,p.2.map (·.token)))) == " +
        list(actual.seen.map(([n, ids]) => "(" + (n === 0 ? ".installing" : ".removing") + "," + list(ids) + ")")),
    );
    check(
      list(scopes.flatMap((_, i) => keys.map((k) => "visible " + f + " " + i + " " + quote(k)))) +
        " == " +
        list(actual.visible),
    );
  }
  compare(initial, before);
  compare(final, sample());
  const middle = await windowStep;
  for (const [step, origin] of [
    [middle, "(" + initial + ".seen.head?.map Prod.snd |>.getD [])"],
    [earlyStep, "(active " + h + ")"],
  ]) {
    const admitted = keys.map((key) => Boolean(services[0].executable(key, scopes[0], step)));
    check(
      list(keys.map((key) => "held " + origin + " " + final + ".live " + quote(key))) + " == " + list(admitted),
    );
  }
  check(initial + ".fault == " + (tag ? "some ." + tag : "none"));
  assert.ok(sampledSeen.length > 0);
  assert.equal(sampledSeen[0][0], false);
  for (const [i, observed] of called.entries()) {
    if (i >= seen.length) continue;
    check("(visited " + (i === 0 ? s : e) + ").length == " + observed.length);
  }
  if (sampled.length) {
    assert.equal(sampled.length, 1);
    check(final + ".pruned == some " + sampled[0]);
  }
  if (reported === "ok" && seen.length === 2) {
    check(final + ".fault == " + (errors.length ? "some .removing" : "none"));
    assert.ok(errors.every((x) => x === "remove notice"));
  } else assert.equal(errors.length, 0);
}
(async () => {
  const ok = reaction(),
    fail = reaction("none", "raised"),
    late = reaction("none", "rejectedPromise");
  for (const seeded of [false, true])
    for (const extra of [false, true]) {
      const edit = seeded ? "drop" : "foreign";
      for (const unload of [false, true])
        for (const problem of ["normal", "raised", "rejectedPromise"])
          for (const end of [false, true]) {
            await scenario(
              [reaction("add", "normal", unload), reaction(edit, problem), reaction("foreign")],
              [reaction("add"), end ? fail : late, reaction("foreign")],
              extra,
              seeded,
            );
          }
      await scenario([ok, fail], [reaction("none", "raised", true)], extra, seeded);
      await scenario([reaction("none", "normal", true)], [ok], extra, seeded);
    }
  for (const named of [false, true]) {
    for (const tag of ["valid", "skipped", "invalid", "corrupt", "inactive", "unloading"])
      await scenario([ok], [ok], false, true, tag, named);
    for (const end of [ok, fail])
      await scenario([reaction("add", "normal", true)], [reaction("drop"), end], false, true, "valid", named);
    for (const first of [fail, late])
      for (const last of [fail, ok])
        await scenario([reaction("add"), first], [reaction("drop"), last], false, true, "valid", named);
  }
  for (const tag of ["skipped", "invalid", "inactive", "unloading"]) await scenario([ok], [ok], false, false, tag);
  fs.writeFileSync(path.join(out, "SetupRollbackObservations.lean"), lines.join("\n") + "\n");
  console.log(runs + " child installation schedules, " + count + " comparisons");
})().catch((e) => {
  console.error(e);
  process.exitCode = 1;
});
