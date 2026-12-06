// Compose the CLI branch, real per-provider queue, RuntimeCredentials and
// request preparer with the SDK fetch recorder used by pi-deepseek-compare.
const assert = require("node:assert/strict"),
  fs = require("node:fs"),
  path = require("node:path");
module.exports = async function compare({
  compiler,
  root,
  out,
  provider,
  attempt,
  signals,
}) {
  const { file, load, declarations, methods } = require("./source-fixture.cjs")(
    compiler,
    root,
  );
  const { ts, only } = require("../lemmascript-catalog/source.cjs")(compiler);
  const { literal } = require("./oracle.cjs");
  const src = (name) => file("coding-agent/src/" + name + ".ts");
  const get = (t, names, env = {}) =>
    load(declarations(t, names), "{" + names.join(",") + "}", env);
  const { RuntimeCredentials } = get(src("core/runtime-credentials"), [
    "RuntimeCredentials",
  ]);
  const rt = src("core/model-runtime");
  const { CredentialSynchronizationError } = get(rt, [
    "CredentialSynchronizationError",
  ]);
  const Runtime = methods(
    rt,
    [
      "enqueueCredentialOperation",
      "synchronizeCredentialState",
      "setRuntimeApiKey",
      "removeRuntimeApiKey",
    ],
    { ...signals, CredentialSynchronizationError },
  );
  const cli = only(
    src("main"),
    (n) => ts.isIfStatement(n) && n.expression.getText() === "parsed.apiKey",
  );
  const applyCli = load(
    "async function applyCli(parsed,sessionOptions,modelRuntime,diagnostics){" +
      cli.getText() +
      "}",
    "applyCli",
  );
  const { parseArgs } = get(src("cli/args"), ["parseArgs", "RESUME_FLAGS"]);
  const config = get(src("core/resolve-config-value"), [
    "resolveHeadersOrThrow",
    "getConfigValueEnvVarNames",
  ]);
  const { composeApiKeyAuth } = get(
    src("core/provider-composer"),
    [
      "configuredApiKey",
      "configuredHeaders",
      "withConfiguredAuth",
      "configContextEnv",
      "composeApiKeyAuth",
    ],
    config,
  );
  const auth = {
    apiKey: composeApiKeyAuth(provider.id, provider, undefined, undefined),
  };
  const code = [
    "import PiRuntimeOverlay",
    "open HarnessSecurity HarnessSecurity.PiDeepSeek HarnessSecurity.PiRuntimeOverlay",
    "set_option linter.unusedVariables false",
    "private def wireFields (p : Packet) := #[p.url,p.verb,p.authorization,p.contentType,p.body]",
  ];
  const checks = {
    observe(term, got) {
      code.push("#guard (" + term + ") == " + literal(got));
    },
  };
  const S = "synchronized",
    F = "syncFailed",
    N = "notStarted",
    id = "deepseek";
  function opTerm([op, p, k, phase]) {
    switch (op) {
      case "cli":
        return (
          ".cli " +
          (p === null ? "none" : "(some " + literal(p) + ")") +
          " " +
          literal(k) +
          " ." +
          phase
        );
      case "set":
        return ".set " + literal(p) + " " + literal(k) + " ." + phase;
      case "remove":
        return ".remove " + literal(p) + " ." + phase;
      case "delete":
        return ".deleteFinished " + literal(p) + " " + (phase === S);
    }
  }
  function runtime(store, failSync = () => false) {
    return Object.assign(new Runtime(), {
      credentials: new RuntimeCredentials(store),
      credentialOperations: new Map(),
      compositionErrors: new Map(),
      recomposeProvider() {},
      models: {
        refresh: async ({ providers, allowNetwork }) => {
          assert.equal(allowNetwork, false);
          return {
            errors: failSync()
              ? new Map([[providers[0], Error("fixture refresh failed")]])
              : new Map(),
          };
        },
      },
      updateModelSnapshot() {},
      refreshProviderAvailability: async () => {},
    });
  }
  const model = provider.getModels()[0],
    set = (p, k, phase = S) => ["set", p, k, phase],
    remove = (p, phase = S) => ["remove", p, null, phase],
    cliOp = (p, k) => ["cli", p, k, S],
    del = (p, ok) => ["delete", p, null, ok ? S : F];
  const histories = [
    [],
    [cliOp(id, "cli-fixture")],
    [cliOp(null, "unbound")],
    [cliOp(id, "")],
    [cliOp("other", "other-only")],
    [cliOp(id, "first"), cliOp("other", "ignored"), set(id, "new")],
    [set(id, ""), set("__proto__", "fixture")],
    [set(id, "retained", F)],
    [set(id, "old"), set(id, "skipped", N)],
    [set(id, "old"), remove(id)],
    [set(id, "old"), remove(id, F)],
    [set(id, "old"), remove(id, N)],
    [set(id, "old"), del(id, false)],
    [set(id, "old"), del(id, true)],
    [set(id, "old"), del("DeepSeek", true)],
    [set("DeepSeek", "caps"), set(id, "clé")],
  ];
  for (const [i, history] of histories.entries()) {
    const slot =
      "(run (fun _ => none) [" + history.map(opTerm).join(",") + "])";
    let failed = false;
    const overlay = {
      checks,
      effective: (disk) => "(effective " + slot + " " + disk + ")",
      checkReads(reads) {
        checks.observe(
          "(match plan " +
            slot +
            ' "deepseek" with | .runtime _ => #[] | .backing p => #[p])',
          reads,
        );
      },
      async attach(manager) {
        manager.providers.set(id, { ...provider, auth });
        const runtimeObj = runtime(
          {
            ...manager.credentials,
            delete: async () => {
              if (failed) throw Error("fixture delete failed");
            },
          },
          () => failed,
        );
        manager.credentials = runtimeObj.credentials;
        for (const [op, p, k, phase] of history) {
          failed = phase === F;
          const options = {
            signal:
              phase === N ? AbortSignal.abort() : new AbortController().signal,
          };
          const diagnostics = [];
          const invoke = () => {
            if (op === "cli")
              return applyCli(
                parseArgs(["--api-key", k]),
                { model: p === null ? undefined : { provider: p } },
                runtimeObj,
                diagnostics,
              );
            if (op === "delete") return manager.credentials.delete(p, options);
            if (op === "set") return runtimeObj.setRuntimeApiKey(p, k, options);
            return runtimeObj.removeRuntimeApiKey(p, options);
          };
          if (phase === S) await invoke();
          else if (op === "delete")
            await assert.rejects(invoke, /fixture delete failed/);
          else if (phase === N)
            await assert.rejects(invoke, { name: "AbortError" });
          else
            await assert.rejects(
              invoke,
              (e) =>
                e instanceof CredentialSynchronizationError &&
                e.providerId === p &&
                (op === "set"
                  ? e.credential.key === k
                  : e.credential === undefined),
            );
          if (op === "cli")
            checks.observe(
              "Pure.overlayCli " + Boolean(k) + " " + (p !== null),
              diagnostics.length ? "diagnostic" : k ? "set" : "skip",
            );
        }
      },
    };
    for (const disk of [
      "absent",
      "other",
      "readError",
      { key: "disk-fixture" },
    ])
      await attempt(
        model,
        disk,
        "ambient-fixture",
        1,
        i % 2 ? [{ status: 503, hint: "", proceed: true }] : [],
        "public overlay turn",
        undefined,
        overlay,
      );
  }
  // Hold a backing read open, then set the same provider before the reply.
  // A runtime map lookup is synchronous; the earlier read keeps its own plan.
  let releaseRead;
  const credentials = new RuntimeCredentials({
    read: () =>
      new Promise((done) => {
        releaseRead = done;
      }),
  });
  const first = credentials.read(id);
  credentials.setRuntimeApiKey(id, "late");
  releaseRead({ type: "api_key", key: "prior" });
  for (const [h, reply] of [
    ["[]", await first],
    ['[.set "deepseek" "late" .synchronized]', await credentials.read(id)],
  ])
    checks.observe(
      "(match effective (run (fun _ => none) " +
        h +
        ') (fun _ => .key "prior") "deepseek" with | .key k => k | _ => "")',
      reply.key,
    );
  // Observe the queue with an unresolved synchronization, a cancelled waiter
  // for the same provider, and an independent provider that can finish first.
  const entered = Promise.withResolvers(),
    release = Promise.withResolvers();
  const queued = runtime({ read: async () => undefined });
  queued.models.refresh = async ({ providers }) => {
    if (providers[0] === id && !blocked) {
      blocked = true;
      entered.resolve();
      await release.promise;
    }
    return { errors: new Map() };
  };
  let blocked = false;
  const head = queued.setRuntimeApiKey(id, "held");
  await entered.promise;
  const cancellation = new AbortController();
  const skipped = queued.setRuntimeApiKey(id, "cancelled", {
    signal: cancellation.signal,
  });
  const settled = assert.rejects(skipped, { name: "AbortError" });
  const next = queued.setRuntimeApiKey(id, "next");
  cancellation.abort();
  await Promise.all([settled, queued.setRuntimeApiKey("other", "independent")]);
  const prefix = [set(id, "held"), set("other", "independent")];
  async function compareSlot(history, providerId) {
    const actual = await queued.credentials.read(providerId);
    checks.observe(
      "(run (fun _ => none) [" +
        history.map(opTerm).join(",") +
        "] " +
        literal(providerId) +
        ").toList.toArray",
      actual ? [actual.key] : [],
    );
  }
  await compareSlot(prefix, id);
  await compareSlot(prefix, "other");
  release.resolve();
  await Promise.all([head, next]);
  await compareSlot([...prefix, set(id, "cancelled", N), set(id, "next")], id);
  // The delete removes the memory entry after, and only after, the backing
  // operation resolves. Keep the backing snapshot independent of its timing.
  for (const ok of [false, true]) {
    const pending = Promise.withResolvers();
    const reader = new RuntimeCredentials({
      read: async () => undefined,
      delete: () => pending.promise,
    });
    reader.setRuntimeApiKey(id, "old");
    const deleting = reader.delete(id);
    const observed = ok ? deleting : assert.rejects(deleting, /store refused/);
    reader.setRuntimeApiKey(id, "new");
    if (ok) pending.resolve();
    else pending.reject(Error("store refused"));
    await observed;
    const history = [set(id, "old"), set(id, "new"), del(id, ok)];
    const actual = await reader.read(id);
    checks.observe(
      "(run (fun _ => none) [" +
        history.map(opTerm).join(",") +
        '] "deepseek").toList.toArray',
      actual ? [actual.key] : [],
    );
  }
  fs.writeFileSync(
    path.join(out, "PiOverlayObservations.lean"),
    code.join("\n") + "\n",
  );
  console.log(
    histories.length +
      " runtime credential histories against four backing results, " +
      (code.length - 4) +
      " overlay checks",
  );
  return async (key) => {
    const receiver = runtime({
      read: async () => {
        throw Error("unexpected backing read during redirect");
      },
    });
    const diagnostics = [];
    await applyCli(
      parseArgs(["--api-key", key]),
      { model },
      receiver,
      diagnostics,
    );
    await receiver.setRuntimeApiKey("other", "other-only");
    assert.deepEqual(diagnostics, []);
    return receiver.credentials;
  };
};
