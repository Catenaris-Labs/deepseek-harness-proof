// Only the surrounding agent services and initial identities are fixtures.
// Restriction validation, ownership tables, parsing and unload execute upstream code.
const fs = require("node:fs"),
  path = require("node:path"),
  assert = require("node:assert/strict");
const [compiler, root, out] = process.argv.slice(2);
const { file, methods, load, declarations } = require("./source-fixture.cjs")(compiler, root);
const { makeFiber, FiberState } = require("./scope-effect-fixture.cjs")(compiler, root);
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
const { INACTIVE } = from(file("../vendor/cordis/src/fiber.ts"), ["INACTIVE"]);
const descriptor = file("subagent/subagent/src/descriptor.ts");
const parsed = from(descriptor, [
  "SUBAGENT_DESCRIPTOR_VERSION",
  "DESCRIPTOR_BASE_KEYS",
  "ONE_SHOT_DESCRIPTOR_KEYS",
  "CONTINUABLE_DESCRIPTOR_KEYS",
  "TOOL_FILTER_KEYS",
  "isRecord",
  "assertKnownKeys",
  "optionalString",
  "optionalStringArray",
  "parseToolFilter",
  "parseSubagentDescriptor",
  "foldSubagentDescriptor",
]);
const { applyChildComposition } = from(
  file("subagent/subagent/src/child-agent.ts"),
  ["SUBAGENT_DELEGATION_CONTEXT", "applyChildOverrides", "applyChildComposition"],
  { SubagentError: Error },
);
const Manager = methods(file("subagent/subagent/src/manager.ts"), ["restoreTarget"], {
  foldSubagentDescriptor: parsed.foldSubagentDescriptor,
  SubagentError: Error,
  brandString: (x) => x,
});
const q = JSON.stringify;
const list = (xs) => "[" + xs.join(",") + "]";
const some = (x) => "(some " + x + ")";
const opt = (x) => (x === undefined ? "none" : some(list(x.map(q))));
const filter = (f) => "⟨" + opt(f.allow) + "," + opt(f.deny) + "⟩";
const known = ["read", "write", "shell"];
const knownTerm = list(known.map(q));
const lines = [
  "import RestoredRestriction",
  "open HarnessSecurity HarnessSecurity.RestrictionOwner",
  "open HarnessSecurity.RestoredRestriction",
  "private def initial : State := {}",
  "private def decoded (s : String) : Lean.Json := (Lean.Json.parse s).toOption.get!",
  "private def wrapped (s : State) (owner : Nat) := (s.retained.filter (fun h => h.owner == owner)).map Handle.token",
  "private def visible (s : State) (scope : Nat) (key : String) := (HarnessSecurity.RestrictionHistory.view (live s) key (some (⟨0,false⟩ : ToolScope.Registration Nat)) [] (scope,none)).isSome",
];
let checks = 0,
  serial = 0;
function check(term) {
  lines.push("#guard " + term);
  checks++;
}
function def(type, term) {
  const id = "case" + serial++;
  lines.push("private def " + id + " : " + type + " := " + term);
  return id;
}
function world() {
  const layers = new storage.ScopedLayers(
    (s) => new ToolLayer(s),
    () => {},
  );
  for (const name of known) layers.global.tools.insert(name, { definition: { name }, when: undefined });
  const scopes = [{}, {}, {}, {}],
    scopeIds = [0, 1, 1, 2];
  const fibers = scopeIds.map(() =>
    Object.assign(makeFiber(), {
      provisions: new Set(),
      context: { emit() {} },
      committed: {},
      _runner: { epoch: INACTIVE, getOuterStack: () => [] },
    }),
  );
  const contexts = fibers.map((f, i) => ({
    [kScope]: scopes[scopeIds[i]],
    effect: f.effect.bind(f),
    get: () => ({ mount: async () => {}, composeFrom() {} }),
    systemPrompt: { context() {}, section() {}, getSectionOrder: () => 0, getContextOrder: () => 0 },
  }));
  for (const ctx of contexts) ctx.tools = Object.assign(new Tools(), { layers, ctx });
  return { fibers, contexts, scopes, scopeIds };
}
async function owners() {
  const w = world(),
    ids = new Map(),
    handles = new Map(),
    tokens = [];
  let state = "initial",
    next = 0;
  function observe() {
    for (const i of [1, 2, 3]) {
      check(
        "wrapped " +
          state +
          " " +
          i +
          " == " +
          list(
            [...w.fibers[i]._disposables].map((h) => {
              assert.ok(ids.has(h));
              return ids.get(h);
            }),
          ),
      );
      for (const key of known)
        check(
          "visible " +
            state +
            " " +
            w.scopeIds[i] +
            " " +
            q(key) +
            " == " +
            Boolean(w.contexts[i].tools.executable(key, w.scopes[w.scopeIds[i]])),
        );
    }
  }
  function invoke(i, f, kind = "direct", fail = "") {
    const fiber = w.fibers[i],
      scope = w.scopeIds[i],
      table = fiber._disposables;
    const snapshot = [...table];
    fiber.uid = fail === "inactive" ? null : 1;
    fiber.state = fail === "unloading" ? FiberState.UNLOADING : FiberState.ACTIVE;
    const id = next++;
    let returned,
      failed = false;
    try {
      if (kind === "child") returned = applyChildComposition(w.contexts[i], undefined, { toolFilter: f });
      else returned = w.contexts[i].tools.restrict(f);
    } catch (e) {
      failed = true;
    }
    assert.equal(failed, Boolean(fail));
    const got = [...table].filter((x) => !snapshot.includes(x));
    assert.equal(got.length, failed ? 0 : 1);
    if (!failed) {
      if (kind === "child") assert.equal(returned, undefined);
      else assert.equal(returned, got[0]);
      ids.set(got[0], id);
      handles.set(id, got[0]);
      tokens[id] = i;
    }
    const req =
      "(⟨some " + scope + "," + filter(f) + "," + knownTerm + "⟩ : HarnessSecurity.RestrictionHistory.Request)";
    state = def(
      "State",
      "install " +
        state +
        " " +
        i +
        " " +
        req +
        " " +
        (fiber.uid !== null) +
        " " +
        (fiber.state === FiberState.UNLOADING) +
        " true",
    );
    observe();
    return id;
  }
  function fire(token) {
    handles.get(token)();
    state = def("State", "release " + state + " ⟨" + tokens[token] + "," + token + "⟩");
    next++;
    observe();
  }
  const open = invoke(1, { deny: ["write"] }, "child");
  const shared = invoke(2, { deny: ["write"] }, "child");
  invoke(3, { allow: [] }, "child");
  const second = invoke(1, { deny: ["shell"] });
  fire(second);
  invoke(1, { allow: ["read", "write"] });
  invoke(1, { deny: ["read"] }, "direct", "unloading");
  invoke(1, { deny: ["write"] }, "direct", "inactive");
  const f = w.fibers[1];
  f.state = FiberState.UNLOADING;
  const blocking = { dependents: new Set([{}]) };
  f.provisions.add(blocking);
  let captured;
  const ordinaryClear = f._disposables.clear.bind(f._disposables);
  f._disposables.clear = () => {
    captured = ordinaryClear();
    return captured;
  };
  const completion = f._unload();
  assert.equal(captured, undefined);
  check("(capture " + state + " 1 #[true]).2.isEmpty");
  observe();
  // A different fiber with the same scope can still change its own restrictions.
  fire(shared);
  const newer = invoke(2, { deny: ["read"] });
  blocking.dependents.clear();
  f._release();
  // The clear has run and the per-wrapper callbacks are awaiting their microtask.
  await Promise.resolve();
  const grab = def("State × List Handle", "capture " + state + " 1 #[false]");
  assert.ok(captured);
  check("(" + grab + ".2.map Handle.token) == " + list(captured.map((h) => ids.get(h))));
  state = grab + ".1";
  observe();
  // After capture but before the queued cleanups run, the same-scope peer
  // installs an equivalent mask and a holder invokes an already captured wrapper.
  const late = invoke(2, { deny: ["write"] }, "child");
  fire(open);
  await completion;
  state = def("State", grab + ".2.foldl release " + state);
  next += captured.length;
  observe();
  // Old wrappers remain idempotent even after a new same-scope registration.
  fire(open);
  fire(newer);
  fire(late);
  for (const i of [2, 3]) {
    const held = [...w.fibers[i]._disposables];
    w.fibers[i].state = FiberState.UNLOADING;
    const shot = def("State × List Handle", "capture " + state + " " + i + " #[]");
    await w.fibers[i]._unload();
    state = def("State", shot + ".2.foldl release " + shot + ".1");
    next += held.length;
    observe();
  }
}
const label = "subagent/descriptor",
  event = (data) => ({ type: label, data });
const base = { version: parsed.SUBAGENT_DESCRIPTOR_VERSION, mode: "continuable", provider: "p", label: "child" };
const noise = { type: "session/event", data: null };
async function cold(events, inherited, preset) {
  const w = world(),
    manager = new Manager(),
    ctx = w.contexts[1],
    signal = new AbortController().signal;
  let wasDisposed = false,
    entered = false,
    mask;
  const source = {
    events,
    inheritedEventCount: inherited,
    header: { agentPreset: preset },
    [Symbol.dispose]() {
      wasDisposed = true;
    },
  };
  manager.trackStartup = (_r, s, fn) => fn(s);
  manager.observeContinuation = async () => source;
  manager.assertAdmitting = () => {};
  manager.resolveCreationAncestry = async () => ({ ancestors: [], path: "child" });
  manager.materialize = async (input) => {
    entered = true;
    mask = input.composition.toolFilter;
    assert.equal(await applyChildComposition(ctx, undefined, input.composition), undefined);
    return ctx;
  };
  let done = false;
  try {
    done = (await manager.restoreTarget({}, "child", signal)) === ctx;
  } catch (e) {
    assert.ok(e instanceof Error);
  }
  assert.equal(wasDisposed, true);
  const term = def(
    "List Row",
    list(events.map((e) => "⟨" + q(e.type) + ",decoded " + q(JSON.stringify(e.data)) + "⟩")),
  );
  const outcome = "historical " + term + " " + inherited;
  const expected = entered ? some(mask ? some("(" + filter(mask) + " : ToolScope.Filter)") : "none") : "none";
  check(outcome + " == " + expected);
  const res = def(
    "Option (State × Option ToolScope.Filter)",
    "resume initial 1 1 " + knownTerm + " " + term + " " + inherited + " true true false true",
  );
  check(res + ".isSome == " + done);
  check("(wrapped (" + res + ".map Prod.fst |>.getD initial) 1).length == " + w.fibers[1]._disposables.length);
  for (const key of known)
    check(
      "visible (" +
        res +
        ".map Prod.fst |>.getD initial) 1 " +
        q(key) +
        " == " +
        Boolean(ctx.tools.executable(key, w.scopes[1])),
    );
}
// Observe the detached descriptor actually handed to materialize. The capture
// deliberately ends at that call; cold() independently exercises restoration.
async function stockCreation() {
  const values = file("util/values/src/index.ts");
  const { snapshotJsonValue } = from(values, [
    "hasIntrinsicConstructor",
    "isIntrinsicObjectPrototype",
    "hasPlainArrayPrototype",
    "hasPlainObjectPrototype",
    "enumerableStringKeys",
    "walkJsonValue",
    "snapshotJsonValue",
  ]);
  const { snapshotSubagentDescriptor } = from(
    descriptor,
    ["SUBAGENT_DESCRIPTOR_VERSION", "snapshotSubagentDescriptor"],
    { snapshotJsonValue },
  );
  const Start = methods(file("subagent/subagent/src/manager.ts"), ["startLocalNamed"], {
    resolveChildDepth: () => 1,
    resolveChildAgentOptions: (_parent, options) => options,
    snapshotSubagentDescriptor,
    captureDelegatedPolicyOverrides: () => ({}),
    SessionLogOffset: (x) => x,
    childSessionMeta: () => ({}),
  });
  for (let bits = 0; bits < 8; bits++) {
    const manager = new Start(),
      signal = new AbortController().signal,
      stop = new Error("materialize observed");
    Object.assign(manager, {
      trackStartup: (_root, s, f) => f(s),
      requirePersistence: () => ({ stat: async () => undefined }),
      assertChildIdAvailable() {},
      assertAdmitting() {},
      resolveDirectory: async () => "/fixture",
      locks: { run: (_id, f) => f() },
    });
    const options = {
      provider: bits & 1 ? "provider-X" : undefined,
      model: bits & 2 ? "model-Y" : undefined,
      reasoningEffort: bits & 4 ? "high" : undefined,
    };
    const spec = { parent: {}, provider: "p", label: "a child", childId: "child", agentOptions: options, signal };
    let saved;
    manager.materialize = async (data) => {
      saved = data.create.descriptor;
      assert.equal(data.composition.toolFilter, undefined);
      throw stop;
    };
    await assert.rejects(
      manager.startLocalNamed(spec, async () => ({}), { root: {}, ancestors: [] }, {}, "child"),
      (e) => e === stop,
    );
    assert.ok(saved);
    const text = (x) => (x === undefined ? "none" : some(q(x)));
    const term = "freshRecord " + [q(spec.provider), q(spec.label), ...Object.values(options).map(text)].join(" ");
    check("(" + term + ") == decoded " + q(JSON.stringify(saved)));
    await cold(
      [
        event({ ...base, toolFilter: { allow: [] } }),
        noise,
        event(saved),
        event({ ...base, toolFilter: { allow: [] } }),
      ],
      1,
    );
  }
}
async function main() {
  await stockCreation();
  await owners();
  const valid = event({ ...base, toolFilter: { deny: ["write", "write"] } });
  const descriptors = [
    null,
    3,
    [],
    {},
    { ...base, version: "3" },
    { ...base, version: 2 },
    { ...base, mode: "other" },
    { ...base, mode: "one-shot" },
    { ...base, provider: 0 },
    { ...base, label: null },
    { ...base, persona: false },
    { ...base, agentReasoningEffort: 4 },
    { ...base, extra: "x" },
    base,
    ...[
      null,
      [],
      {},
      1,
      { allow: [], extra: true },
      { deny: null },
      { allow: 3 },
      { allow: ["write", 1] },
      { deny: [] },
      { allow: [] },
      { allow: ["read", "read"], deny: ["shell"] },
      { deny: ["unknown"] },
      { allow: ["run_code"] },
    ].map((toolFilter) => ({ ...base, toolFilter })),
  ];
  for (const [i, v] of descriptors.entries()) {
    await cold([valid, noise, event(v), valid], 1, i % 2 ? "standard" : undefined);
    await cold([event(v), noise, valid, event(v)], 1, i % 2 ? undefined : "standard");
  }
  await cold([valid, noise], 2);
  await cold([noise], 0);
  fs.writeFileSync(path.join(out, "RestrictionOwnerObservations.lean"), lines.join("\n") + "\n");
  console.log(checks + " descriptor, mask, fiber ownership and teardown observations");
}
main().catch((e) => {
  console.error(e);
  process.exitCode = 1;
});
