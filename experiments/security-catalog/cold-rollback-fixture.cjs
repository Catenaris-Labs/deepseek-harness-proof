// Execute the pinned manager and the agent factory's actual maintenance callback.
// Persistence, ancestry, capacity, the machine and its host registries are fixtures.
module.exports = function makeColdDriver(compiler, root) {
  const assert = require("node:assert/strict");
  const { ts, decl, only } = require("../lemmascript-catalog/source.cjs")(compiler);
  const { file, load, methods, declarations } = require("./source-fixture.cjs")(compiler, root);
  const from = (tree, names, env = {}) => load(declarations(tree, names), "({" + names.join(",") + "})", env);
  const descriptor = file("subagent/subagent/src/descriptor.ts"),
    manager = file("subagent/subagent/src/manager.ts");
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
  const loop = file("core/agent-loop/src/index.ts");
  const maintenance = only(
    decl(loop, "initializeAgent"),
    (n) => ts.isCallExpression(n) && n.expression.getText() === "agent.runMaintenance",
  ).arguments[0];
  const block = only(maintenance, ts.isTryStatement);
  const failed = block.catchClause.block.statements.map((n) => n.getText().replace(/\s+/g, ""));
  assert.deepEqual(failed, ["agent.cancel({kind:'disposed'},{keepInbox:true})", "throwerror"]);
  const publish = load(
    "async function run(agent,loopCtx,setup,signal){const abort={signal},id=agent.id;" +
      "const assertLive=()=>signal.throwIfAborted();let publication,detachAgent,detachSession,ready;" +
      "const stored=undefined,session=agent.session,callerSignal=undefined,onCallerAbort=()=>{},source='startup',dispose=()=>{};" +
      "return await agent.runMaintenance(" +
      maintenance.getText() +
      ");}",
    "run",
    from(loop, ["raceAbort"]),
  );
  const { observeLocalFailure } = from(file("subagent/subagent/src/activation.ts"), ["observeLocalFailure"]);
  const subagentError = class extends Error {
    constructor(msg, code, options) {
      super(msg, options);
      this.code = code;
    }
  };
  return async function cold(ctx, compose, mode, named) {
    const Manager = methods(manager, ["restoreTarget", "materializeTracked"], {
      ...parsed,
      observeLocalFailure,
      applyChildComposition: compose,
      SubagentError: subagentError,
      brandString: (x) => x,
      randomUUID: () => "fixture-run",
    });
    const trace = [],
      signal = new AbortController().signal,
      id = "child",
      label = "subagent/descriptor";
    const record = {
      version: parsed.SUBAGENT_DESCRIPTOR_VERSION,
      mode: "continuable",
      provider: "p",
      label: "child",
    };
    const data = { ...record };
    if (mode !== "skipped") data.toolFilter = { deny: [mode === "invalid" ? "missing" : "read"] };
    if (mode === "corrupt") data.version = -1;
    const rows = [
        { type: label, data: { ...record, toolFilter: { deny: ["inherited"] } } },
        { type: "unrelated", data: null },
        { type: label, data },
        { type: label, data: record },
      ],
      inherited = 1;
    let closed = false;
    const source = {
      events: rows,
      inheritedEventCount: inherited,
      header: { agentPreset: named ? "fixture" : undefined },
      [Symbol.dispose]() {
        closed = true;
      },
    };
    ctx.get = () => ({ mount: async () => {} });
    ctx.on = () => {};
    ctx.sessions = { enter: () => () => {}, announce: () => trace.push("sessionAnnounced") };
    const agent = {
      id,
      ctx,
      session: { id, seq: 0 },
      runMaintenance: (fn) => fn(),
      cancel(cause, options) {
        assert.equal(cause.kind, "disposed");
        assert.equal(options.keepInbox, true);
        trace.push("cancelKeepInbox");
      },
    };
    const registry = {
      agents: {
        enter: () => {
          trace.push("agentEnter");
          return () => {};
        },
        announce: async () => {
          trace.push("agentAnnounce");
        },
      },
    };
    const mgr = Object.assign(new Manager(), {
      trackStartup: (_r, s, fn) => fn(s),
      observeContinuation: async () => source,
      assertAdmitting() {},
      resolveCreationAncestry: async () => ({ ancestors: [], path: "child" }),
      materialize(input) {
        return this.materializeTracked(input, () => {});
      },
      ownerCtx: {
        agents: {
          resume: (opts) =>
            publish.call({ appendUnstoredSuffix: async () => {} }, agent, registry, opts.setup, opts.signal),
        },
      },
      resident: { set: () => trace.push("resident") },
      host: {
        emitLifecycle: (name) => {
          assert.equal(name, "subagent/start");
          trace.push("subagentStart");
        },
      },
      runInfo: () => ({}),
    });
    let result;
    try {
      await mgr.restoreTarget({}, id, signal);
      result = "ok";
    } catch (error) {
      assert.equal(error.code, "NOT_RESUMABLE");
      result = error.cause?.message ?? "invalid descriptor";
    }
    assert.ok(closed);
    return { trace, rows, inherited, result };
  };
};
