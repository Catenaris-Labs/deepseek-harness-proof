const assert = require("node:assert/strict"),
  fs = require("node:fs"),
  path = require("node:path");
module.exports = async function compare({
  compiler,
  root,
  out,
  Models,
  provider,
  prepare,
  dispatch,
}) {
  const { file, declarations, load } = require("./source-fixture.cjs")(
    compiler,
    root,
  );
  function get(loc, names, bindings = {}) {
    return load(
      declarations(file("coding-agent/src/core/" + loc + ".ts"), names),
      "{" + names.join(",") + "}",
      bindings,
    );
  }
  const { RuntimeCredentials } = get("runtime-credentials", [
    "RuntimeCredentials",
  ]);
  const { composeApiKeyAuth } = get(
    "provider-composer",
    [
      "composeApiKeyAuth",
      "configuredApiKey",
      "configuredHeaders",
      "configContextEnv",
      "withConfiguredAuth",
    ],
    get("resolve-config-value", [
      "getConfigValueEnvVarNames",
      "resolveHeadersOrThrow",
    ]),
  );
  const stock = {
    ...provider,
    auth: {
      apiKey: composeApiKeyAuth(provider.id, provider, undefined, undefined),
    },
  };
  const model = provider.getModels()[0],
    ctx = { messages: [{ role: "user", content: "fixed public turn" }] };
  const l = (s) =>
    JSON.stringify(s).replace(/\\u00([0-9a-f]{2})/g, (_, h) => "\\x" + h);
  const opt = (s) => (s === undefined ? "none" : "(some " + l(s) + ")"),
    strings = (xs) => "[" + xs.map(l).join(",") + "]";
  const output = [
    "import PiRequestKey",
    "open HarnessSecurity HarnessSecurity.PiRequestKey HarnessSecurity.PiDeepSeek",
    "private def render (p : Packet) := [p.url,p.verb,p.authorization,p.contentType,p.body]",
    "private def check (r : Request) (slot : Option String) (record : Record) (host : Option String) (model body : String)",
    "    (retry : Bool) (serviceRead diskRead hostRead : Bool) (grant : Option (String × String)) (key : Option String)",
    "    (wire : List (List String)) : Bool :=",
    '  let slots := fun id => if id = "deepseek" then slot else some "foreign-runtime"',
    '  let disk := fun id => if id = "deepseek" then record else .key "foreign-disk"',
    '  let ambient := fun name => if name = "DEEPSEEK_API_KEY" then host else some "foreign-env"',
    "  let sel := selectKey r slots disk ambient",
    '  let failures := if retry then [⟨true,some 503,"",true⟩] else []',
    "  consultsStore r == serviceRead && sel.diskRead == diskRead && sel.hostEnvRead == hostRead && sel.grant.map (fun g => (g.source,g.key)) == grant &&",
    "    prepared r sel == key && (requests model body r slots disk ambient 1 failures).map render == wire",
  ];
  let count = 0,
    packetCount = 0,
    referenceBody;
  async function scenario({ supplied, local, ambient, slot, rec, retry }) {
    const reads = [],
      serviceReads = [],
      hostReads = [],
      packets = [];
    const store = new RuntimeCredentials({
      read: async (id) => {
        reads.push(id);
        assert.equal(id, model.provider);
        if (rec === "readError") throw Error("fixture disk read error");
        if (rec === "other") return { type: "oauth" };
        return rec === undefined ? undefined : { type: "api_key", key: rec };
      },
    });
    store.setRuntimeApiKey("foreign", "foreign-runtime");
    if (slot !== undefined) store.setRuntimeApiKey(model.provider, slot);
    const read = store.read.bind(store);
    store.read = (id, opts) => {
      serviceReads.push(id);
      assert.equal(id, model.provider);
      return read(id, opts);
    };
    const manager = Object.assign(new Models(), {
      providers: new Map([[stock.id, stock]]),
      credentials: store,
      authContext: {
        env: async (name) => {
          hostReads.push(name);
          assert.equal(name, "DEEPSEEK_API_KEY");
          return ambient;
        },
      },
    });
    const auth = manager.getAuth.bind(manager);
    let grant,
      key,
      phase = "prepare";
    manager.getAuth = async (...args) => {
      const res = await auth(...args);
      if (res) grant = [res.source, res.auth.apiKey];
      return res;
    };
    const fetch = async (url, init) => {
      const headers = new Headers(init.headers);
      packets.push([
        url,
        init.method,
        headers.get("authorization"),
        headers.get("content-type"),
        init.body,
      ]);
      if (retry && packets.length === 1)
        return new Response('{"error":{"message":"fixture"}}', {
          status: 503,
          headers: {
            "content-type": "application/json",
            "retry-after-ms": "0",
          },
        });
      return new Response("data: [DONE]\n\n", {
        headers: { "content-type": "text/event-stream" },
      });
    };
    try {
      const req = await prepare(manager, model, {
        ...(supplied === undefined ? {} : { apiKey: supplied }),
        ...(local === undefined ? {} : { env: { DEEPSEEK_API_KEY: local } }),
        fetch,
        maxRetries: 1,
        maxRetryDelayMs: 100,
      });
      key = req.options.apiKey;
      phase = "adapter";
      await dispatch(req.model, ctx, req.options);
    } catch (error) {
      if (phase === "prepare")
        assert.match(
          error.message,
          /Provider is not configured|Credential store read failed/,
        );
      else if (key === "")
        assert.equal(
          error.message,
          "No API key for provider: " + model.provider,
        );
      else assert.ok(error instanceof TypeError, error.stack);
    }
    assert.ok(
      serviceReads.length <= 1 && reads.length <= 1 && hostReads.length <= 1,
    );
    for (const packet of packets) {
      referenceBody ??= packet[4];
      assert.equal(packet[4], referenceBody);
    }
    assert.ok(referenceBody);
    const record =
      rec === undefined
        ? ".absent"
        : rec === "other" || rec === "readError"
          ? "." + rec
          : "(.key " + l(rec) + ")";
    output.push(
      "#guard check ⟨" +
        opt(supplied) +
        "," +
        opt(local) +
        "⟩ " +
        opt(slot) +
        " " +
        record +
        " " +
        opt(ambient) +
        " " +
        l(model.id) +
        " " +
        l(referenceBody) +
        " " +
        [
          retry,
          serviceReads.length === 1,
          reads.length === 1,
          hostReads.length === 1,
        ].join(" ") +
        " " +
        (grant ? "(some (" + grant.map(l).join(",") + "))" : "none") +
        " " +
        opt(key) +
        " [" +
        packets.map(strings).join(",") +
        "]",
    );
    count++;
    packetCount += packets.length;
  }
  await scenario({ supplied: "first-request", rec: "readError", retry: true });
  for (const supplied of [undefined, "", "request-value", "clé"])
    for (const local of [undefined, "", "scoped-value"])
      for (const [rec, slot] of [
        [undefined, undefined],
        ["disk-value", undefined],
        ["", undefined],
        ["other", ""],
        ["readError", "runtime-value"],
        ["readError", undefined],
      ])
        for (const ambient of [undefined, "host-value"])
          await scenario({
            supplied,
            local,
            slot,
            rec,
            ambient,
            retry: count % 3 === 0,
          });
  for (const supplied of ["   ", "invalid\nvalue", "λ"])
    await scenario({
      supplied,
      slot: "runtime-value",
      rec: "disk-value",
      local: "scoped-value",
      ambient: "host-value",
      retry: false,
    });
  fs.writeFileSync(
    path.join(out, "PiRequestKeyObservations.lean"),
    output.join("\n") + "\n",
  );
  console.log(
    count +
      " request credential cases, " +
      packetCount +
      " observed SDK fetches",
  );
};
