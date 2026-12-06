// No network: exercise a fresh Pi client, SDK credential chain, temporary
// projected-token file, token request and Messages request in the same process.
const assert = require("node:assert/strict");
const fs = require("node:fs/promises");
const path = require("node:path");
const [compiler, pi, out] = process.argv.slice(2);
const { file, load, declarations } = require("./source-fixture.cjs")(
  compiler,
  pi,
);
const { oracle, literal } = require("./oracle.cjs");
const sdk = require("./pi-transport-dependency.cjs")(pi, "@anthropic-ai/sdk");
const { Anthropic } = require(path.join(sdk, "client.js"));
const api = file("ai/src/api/anthropic-messages.ts");
const code = (tree, names) => declarations(tree, names);
const keys = [
  "FEDERATION_RULE_ID",
  "ORGANIZATION_ID",
  "IDENTITY_TOKEN_FILE",
  "SERVICE_ACCOUNT_ID",
  "WORKSPACE_ID",
].map((n) => "ANTHROPIC_" + n);
const constants = load(
  code(
    file("ai/src/env-api-keys.ts"),
    keys.map((k) => k + "_ENV"),
  ),
  "({" + keys.map((k) => k + "_ENV").join(",") + "})",
);
const { decl } = require("../lemmascript-catalog/source.cjs")(compiler);
const cacheDecl = decl(api, "federationClient").parent.parent.getText();
const makeClient = load(
  cacheDecl +
    "\n" +
    code(api, [
      "PiAnthropic",
      "mergeHeaders",
      "isOAuthToken",
      "createClient",
      "getAnthropicCompat",
    ]),
  "createClient",
  {
    Anthropic,
    getIdentityHeaders: () => ({}),
  },
);
const checks = oracle(out, "PiFederationObservations", "PiFederation", [
  "open PiFederation",
]);
const lookup = (obj) =>
  "(fun k => " +
  Object.entries(obj)
    .map(
      ([k, v]) =>
        "if k = " + literal(k) + " then some " + literal(v) + " else ",
    )
    .join("") +
  "none)";
function leanText(x) {
  if (x.length > 1000)
    return "(String.ofList (List.replicate " + Array.from(x).length + " '🙂'))";
  if (/[\u0000-\u001f]/u.test(x))
    return (
      "(String.ofList ([" +
      Array.from(x, (c) => c.codePointAt(0)).join(",") +
      "] |>.map Char.ofNat))"
    );
  return literal(x);
}
const json = (obj) =>
  new Response(JSON.stringify(obj), {
    headers: { "content-type": "application/json" },
  });
async function sample(
  dir,
  {
    text = "synthetic-assertion",
    omit,
    header,
    headerValue = " fixture ",
    key,
    provider = "anthropic",
    optional = false,
    inherit = false,
  },
) {
  const filename = path.join(dir, "fixture-identity");
  if (text === null) await fs.rm(filename, { force: true });
  else await fs.writeFile(filename, text, { mode: 0o600 });
  const values = ["rule-A", "org-A", filename, 'account"A', "workspace-A"];
  const request = {},
    processEnv = {},
    bun = {};
  keys.forEach((name, i) => {
    if (i === omit || (i > 2 && !optional)) return;
    (inherit ? [request, processEnv, bun][i % 3] : request)[name] = values[i];
    if (inherit && i % 3 !== 0) request[name] = "";
  });
  const env = load(
    code(file("ai/src/utils/provider-env.ts"), ["getProviderEnvValue"]),
    "getProviderEnvValue",
    {
      process: { env: processEnv },
      getBunSandboxEnvValue: (k) => bun[k],
    },
  );
  const gate = load(
    code(api, ["hasHeader", "hasRequestAuth", "getAnthropicFederation"]),
    "({hasRequestAuth,getAnthropicFederation})",
    { getProviderEnvValue: env, ...constants },
  );
  const model = { provider, baseUrl: "https://api.anthropic.com" };
  const headers = header ? { [header]: headerValue } : undefined;
  const hasAuth = gate.hasRequestAuth(key, headers);
  const config = gate.getAnthropicFederation(model, key, headers, request);
  const e =
    "(⟨" +
    [request, processEnv, bun].map(lookup).join(",") +
    "⟩ : Environment)";
  const opt = (v) => (v == null ? "none" : "(some " + literal(v) + ")");
  const entries = Object.entries(headers ?? {}).map(
    ([k, v]) =>
      "(" +
      literal(k.toLowerCase()) +
      "," +
      (v == null ? "none" : "some " + leanText(v)) +
      ")",
  );
  const auth = "(requestAuth " + opt(key) + " [" + entries.join(",") + "])";
  checks.observe(auth, hasAuth);
  const args = literal(provider) + " " + auth + " " + e;
  const fields = config
    ? [
        config.authentication.federation_rule_id,
        config.organization_id,
        config.authentication.identity_token.path,
        config.authentication.service_account_id ?? "",
        config.workspace_id ?? "",
      ]
    : [];
  checks.observe(
    "(((selected " +
      args +
      ').toList.flatMap fun c => [c.rule,c.org,c.file,c.account.getD "",c.workspace.getD ""]).toArray)',
    fields,
  );
  let exchange;
  const messages = [];
  if (config) {
    const fetch = async (url, init) => {
      const target = String(url);
      if (target === "https://api.anthropic.com/v1/oauth/token") {
        assert.equal(exchange, undefined);
        assert.equal(init.redirect ?? "follow", "follow");
        assert.equal(
          new Headers(init.headers).get("content-type"),
          "application/json",
        );
        exchange = [target, init.method, init.body];
        return json({
          access_token: "issued-fixture-access",
          token_type: "Bearer",
          expires_in: 3600,
        });
      }
      assert.equal(new URL(target).origin, "https://api.anthropic.com");
      assert.equal(new URL(target).pathname, "/v1/messages");
      messages.push(new Headers(init.headers).get("authorization"));
      return json({ type: "message", content: [] });
    };
    const { client } = makeClient(
      model,
      undefined,
      headers,
      fetch,
      undefined,
      undefined,
      config,
    );
    const send = client.beta.messages
      .create(
        {
          model: "fixture",
          max_tokens: 1,
          messages: [{ role: "user", content: "public" }],
        },
        { maxRetries: 0 },
      )
      .asResponse();
    if (text === null || !text.trim() || text.trim().length > 16384) {
      await assert.rejects(send, /identity token|assertion limit/i);
      assert.equal(exchange, undefined);
      assert.deepEqual(messages, []);
    } else {
      await send;
      assert.ok(exchange);
      assert.equal(messages.length, 1);
      const expected =
        messages[0] === null
          ? "some none"
          : "some (some " + literal(messages[0]) + ")";
      checks.observe(
        '(messageAuthorization "issued-fixture-access" [' +
          entries.join(",") +
          "] == " +
          expected +
          ")",
        true,
      );
    }
  }
  const read =
    text === null
      ? "(fun _ => none)"
      : "(fun p => if p = " +
        literal(filename) +
        " then some " +
        leanText(text) +
        " else none)";
  const result = "(prepare " + args + " " + read + ")";
  if (text && text.length > 1000) {
    checks.observe(result + ".isSome", Boolean(exchange));
    if (exchange) assert.equal(JSON.parse(exchange[2]).assertion, text);
  } else {
    const projection =
      "(" +
      result +
      ".toList.flatMap fun x => [Pure.afBase ++ Pure.afEndpoint,Pure.afMethod,payload x]).toArray";
    checks.observe(projection, exchange ?? []);
  }
}
(async () => {
  // Keep the installed SDK independent of any local operator configuration.
  for (const k of Object.keys(process.env))
    if (k.startsWith("ANTHROPIC_")) delete process.env[k];
  const dir = await fs.mkdtemp(path.join(path.resolve(out), "pi-fed-"));
  try {
    for (const c of [
      {},
      { optional: true, inherit: true, text: ' \uFEFFtest"\\正文🙂 \r\n' },
      { omit: 0 },
      { omit: 1 },
      { omit: 2 },
      { key: "fixture-key" },
      { header: "AUTHORIZATION" },
      { header: "X-Api-Key" },
      { header: "Cf-Aig-Authorization" },
      { header: "Authorization", headerValue: "  " },
      { header: "authorization", headerValue: null },
      { key: " " },
      { provider: "other" },
      { text: null },
      { text: " \t\r\n" },
      { text: "🙂".repeat(8192) },
      { text: "🙂".repeat(8193) },
    ])
      await sample(dir, c);
    console.log(
      "Pi federation configuration and first-exchange observations:",
      checks.write(),
    );
  } finally {
    await fs.rm(dir, { recursive: true, force: true });
  }
})().catch((e) => {
  console.error(e);
  process.exitCode = 1;
});
