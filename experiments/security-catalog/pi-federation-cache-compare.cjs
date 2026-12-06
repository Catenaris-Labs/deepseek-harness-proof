const assert = require("node:assert/strict");
const fs = require("node:fs/promises");
const path = require("node:path");
const [compiler, pi, out] = process.argv.slice(2);
const sdk = require("./pi-transport-dependency.cjs")(pi, "@anthropic-ai/sdk");
const { TokenCache } = require(
  path.join(sdk, "lib/credentials/token-cache.js"),
);
const { file, load, declarations } = require("./source-fixture.cjs")(
  compiler,
  pi,
);
const { literal, oracle } = require("./oracle.cjs");
const makeClient = require("./pi-federation-client-fixture.cjs")(
  compiler,
  pi,
  sdk,
);
const defs = ["open FederationClient FederationTokenCache PiFederation"];
const check = oracle(
  out,
  "FederationCacheObservations",
  "FederationTokenCache",
  defs,
);
const optional = (v) =>
  v === undefined ? "none" : "(some " + literal(v) + ")";
const flush = () => new Promise((resolve) => setImmediate(resolve));
let serial = 0;
function define(type, term) {
  const id = "fc" + ++serial;
  defs.push("private def " + id + " : " + type + " := " + term);
  return id;
}

async function clients(dir) {
  const api = file("ai/src/api/anthropic-messages.ts");
  const names = [
    "FEDERATION_RULE_ID",
    "ORGANIZATION_ID",
    "IDENTITY_TOKEN_FILE",
    "SERVICE_ACCOUNT_ID",
    "WORKSPACE_ID",
  ];
  const keys = names.map((n) => "ANTHROPIC_" + n + "_ENV");
  const constants = load(
    declarations(file("ai/src/env-api-keys.ts"), keys),
    "({" + keys.join(",") + "})",
  );
  const configure = load(
    declarations(api, [
      "hasHeader",
      "hasRequestAuth",
      "getAnthropicFederation",
    ]),
    "getAnthropicFederation",
    {
      ...constants,
      getProviderEnvValue: (k, env) => env[k] || undefined,
    },
  );
  const fileA = path.join(dir, "a"),
    fileB = path.join(dir, "b");
  await fs.writeFile(fileA, "file-A");
  await fs.writeFile(fileB, "file-B");
  const identities = new Map(),
    fetches = new Map(),
    clones = new Set(),
    packets = [];
  let parent = "none",
    mint = 0,
    table = define("Table", "fun _ => {}");
  const json = (obj) =>
    new Response(JSON.stringify(obj), {
      headers: { "content-type": "application/json" },
    });
  function transport(id) {
    if (!fetches.has(id))
      fetches.set(id, async (url, init) => {
        const dest = String(url);
        if (dest.endsWith("/v1/oauth/token")) {
          const body = JSON.parse(init.body),
            token = "issued-" + ++mint;
          packets.push([
            "exchange",
            String(id),
            body.organization_id,
            body.workspace_id ?? "",
            body.assertion,
            token,
            init.body,
          ]);
          return json({
            access_token: token,
            token_type: "Bearer",
            expires_in: 3600,
          });
        }
        assert.equal(new URL(dest).pathname, "/v1/messages");
        packets.push([
          "message",
          String(id),
          new Headers(init.headers).get("authorization"),
        ]);
        return json({ type: "message", content: [] });
      });
    return fetches.get(id);
  }
  function build({
    base = "https://api.anthropic.com",
    org = "org",
    rule = "rule",
    fileName = fileA,
    account,
    workspace,
    fetchId = 0,
    direct = false,
  } = {}) {
    const model = { provider: "anthropic", baseUrl: base };
    const values = [rule, org, fileName, account, workspace];
    const env = Object.fromEntries(
      keys.map((k, i) => [constants[k], values[i]]),
    );
    const config = configure(
      model,
      direct ? "fixture" : undefined,
      undefined,
      env,
    );
    const { client } = makeClient(
      model,
      direct ? "fixture" : undefined,
      undefined,
      transport(fetchId),
      undefined,
      undefined,
      config,
    );
    if (direct) {
      assert.equal(config, undefined);
      return;
    }
    assert.ok(!clones.has(client));
    clones.add(client);
    const state = client._authState;
    assert.ok(state.tokenCache);
    if (!identities.has(state)) identities.set(state, identities.size + 1);
    const gen = identities.get(state);
    const fields =
      "⟨" +
      [
        literal(rule),
        literal(org),
        literal(fileName),
        optional(account),
        optional(workspace),
      ].join(",") +
      "⟩";
    const req = define(
      "FederationClient.Request",
      "⟨" + literal(base) + "," + fields + ",some " + fetchId + "⟩",
    );
    check.observe(
      "wireKey " + literal(base) + " " + req + ".config",
      JSON.stringify([base, config]),
    );
    const h = define("Parent", "acquire " + parent + " " + req);
    parent = "(some " + h + ")";
    check.observe(h + ".generation", gen);
    return { client, gen, fetchId, org, workspace, req, handle: h };
  }
  async function send(h, exchanged, token) {
    const offset = packets.length;
    const remaining = h.client._authState.tokenCache.cached?.expiresAt;
    const clock = Math.floor(Date.now() / 1000);
    const r =
      remaining == null
        ? "none"
        : "(some (" + Math.ceil(remaining - clock) + "))";
    const generation = h.handle + ".generation";
    const action = define(
      "Read",
      "get (" + table + " " + generation + ") " + r + " " + clock,
    );
    table = define(
      "Table",
      "routed " + table + " (" + generation + ",.read " + r + " " + clock + ")",
    );
    const read =
      "(fun (p : String) => if p = " +
      literal(fileA) +
      " then " +
      literal(await fs.readFile(fileA, "utf8")) +
      " else if p = " +
      literal(fileB) +
      " then " +
      literal(await fs.readFile(fileB, "utf8")) +
      ' else "")';
    await h.client.beta.messages
      .create(
        {
          model: "fixture",
          max_tokens: 1,
          messages: [{ role: "user", content: "public" }],
        },
        { maxRetries: 0 },
      )
      .asResponse();
    const wire = packets.slice(offset),
      exchange = wire.filter((row) => row[0] === "exchange");
    assert.deepEqual(
      wire.map((row) => row[0]),
      exchanged === null ? ["message"] : ["exchange", "message"],
    );
    if (exchanged !== null)
      assert.deepEqual(exchange[0].slice(1, 6), [
        String(h.fetchId),
        h.org,
        h.workspace ?? "",
        exchanged,
        token,
      ]);
    check.observe(
      "(" +
        action +
        ".started.toList.map (fun _ => payload ⟨" +
        h.req +
        ".config, JsText.trim (" +
        read +
        " " +
        h.req +
        ".config.file)⟩)).toArray",
      exchange.map((row) => row[6]),
    );
    if (exchange.length) {
      const response = literal(exchange[0][5]);
      table = define(
        "Table",
        "routed " +
          table +
          " (" +
          generation +
          ",.settle (" +
          action +
          ".started.getD (0,false)).1 (some " +
          response +
          "))",
      );
    }
    const message = wire.at(-1);
    assert.deepEqual(message, [
      "message",
      String(h.fetchId),
      "Bearer " + token,
    ]);
    const result =
      "(match " +
      action +
      ".answer with | .ready v => some v | .waitFor _ => (" +
      table +
      " " +
      generation +
      ").cached)";
    check.observe(
      "(" +
        result +
        ".toList.flatMap (fun v => ((messageAuthorization v []).join).toList)).toArray",
      [message[2]],
    );
  }
  const first = build();
  await send(first, "file-A", "issued-1");
  await fs.writeFile(fileA, "rotated");
  const second = build();
  await send(second, null, "issued-1");
  build({ direct: true });
  await send(build(), null, "issued-1");
  await send(build({ workspace: "ws" }), "rotated", "issued-2");
  await send(first, null, "issued-1");
  await send(build(), "rotated", "issued-3");
  await send(build({ fileName: fileB }), "file-B", "issued-4");
  const otherFetch = build({ fileName: fileB, fetchId: 1 });
  await send(otherFetch, "file-B", "issued-5");
  build({ org: '"\\x', account: "a", workspace: "ws" });
  build({ org: '"\\x', account: "a", workspace: "ws" });
  build({ org: '"\\x', account: "a" });
  build({ rule: "规则🙂" });
  build({ base: "https://api.anthropic.com/alternate" });
}

// Drive the actual SDK promises. Advance the clock only when every scheduled
// handler has had a chance to run; missing responses remain outstanding.
async function cacheHistory() {
  let clock = 1000,
    model = define("State", "{}");
  const oldClock = Date.now;
  Date.now = () => clock * 1000;
  try {
    const jobs = [],
      pendingIds = new Map(),
      waiters = [],
      actions = [];
    const cache = new TokenCache(
      (opts) =>
        new Promise((resolve, reject) =>
          jobs.push({ resolve, reject, force: opts?.forceRefresh === true }),
        ),
    );
    function snapshot() {
      const id = pendingIds.get(cache.pendingRefresh);
      check.observe(
        "(" + model + ".cached.toList).toArray",
        cache.cached ? [cache.cached.token] : [],
      );
      check.observe(model + ".forced", cache.nextForce);
      check.observe(
        "(" + model + ".pending.toList).toArray",
        id === undefined ? [] : [id],
      );
    }
    async function get() {
      const number = jobs.length,
        t = cache.cached?.expiresAt;
      const remaining =
        t == null ? "none" : "(some (" + Math.ceil(t - clock) + "))";
      const elapsed = clock - cache.lastAdvisoryError;
      const r = define(
        "Read",
        "get " + model + " " + remaining + " (" + elapsed + ")",
      );
      const observed = {};
      cache.getToken().then(
        (v) => {
          observed.value = v;
        },
        () => {
          observed.failed = true;
        },
      );
      await flush();
      if (jobs.length > number) pendingIds.set(cache.pendingRefresh, number);
      const id = pendingIds.get(cache.pendingRefresh);
      const answer =
        observed.value === undefined
          ? ".waitFor " + id
          : ".ready " + literal(observed.value);
      assert.ok(observed.value !== undefined || id !== undefined);
      actions.push("(.read " + remaining + " (" + elapsed + "))");
      if (observed.value === undefined) {
        waiters.push([id, observed, r, actions.length]);
        check.observe("(readResult " + r + " []).isSome", false);
      }
      check.observe("(" + r + ".answer == " + answer + ")", true);
      check.observe(
        "(" +
          r +
          '.started.toList.map (fun (n,b) => toString n ++ ":" ++ toString b)).toArray',
        jobs.length > number ? [number + ":" + jobs[number].force] : [],
      );
      model = define("State", r + ".nextState");
      snapshot();
    }
    async function settle(id, value, expires) {
      if (value === null) jobs[id].reject(Error("fixture refresh refused"));
      else jobs[id].resolve({ token: value, expiresAt: expires });
      await flush();
      const event = "(.settle " + id + " " + optional(value ?? undefined) + ")";
      actions.push(event);
      for (const [ticket, returned, read, start] of waiters)
        if (ticket === id) {
          if (value === null) assert.equal(returned.failed, true);
          else assert.equal(returned.value, value);
          const reply = returned.failed
            ? "some none"
            : "some (some " + literal(returned.value) + ")";
          check.observe(
            "(readResult " +
              read +
              " [" +
              actions.slice(start).join(",") +
              "] == " +
              reply +
              ")",
            true,
          );
        }
      model = define("State", "step " + model + " " + event);
      snapshot();
    }
    const invalidate = () => {
      cache.invalidate();
      actions.push(".invalidate");
      model = define("State", "step " + model + " .invalidate");
      snapshot();
    };
    await get();
    await get();
    await settle(0, "one", 1120.5);
    await get();
    clock = 1001;
    await get();
    await get();
    await settle(1, null);
    clock = 1005;
    await get();
    clock = 1006;
    await get();
    await settle(2, "two", 1036);
    await get();
    await get();
    await settle(3, "three", 1036.5);
    await get();
    await settle(4, "four", 1126);
    await get();
    await settle(5, "five", null);
    await get();
    invalidate();
    await get();
    await settle(6, "six", 2000);
    await get();
    invalidate();
    await get();
    await get();
    await settle(7, null);
    await get();
    await settle(8, "eight", null);
  } finally {
    Date.now = oldClock;
  }
}
(async () => {
  for (const k of Object.keys(process.env))
    if (k.startsWith("ANTHROPIC_")) delete process.env[k];
  const dir = await fs.mkdtemp(path.join(path.resolve(out), "pi-cache-"));
  try {
    await clients(dir);
    await cacheHistory();
    console.log("Pi federation cache observations:", check.write());
  } finally {
    await fs.rm(dir, { recursive: true, force: true });
  }
})().catch((e) => {
  console.error(e);
  process.exitCode = 1;
});
