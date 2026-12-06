const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const [compiler, pi, out] = process.argv.slice(2);
const { ts, parse, decl, only, pinned } =
  require("../lemmascript-catalog/source.cjs")(compiler);
const { file } = require("./source-fixture.cjs")(compiler, pi);
const sdk = require("./pi-transport-dependency.cjs")(pi, "@anthropic-ai/sdk");
const sdkFile = (name) =>
  parse(fs.readFileSync(path.join(sdk, "src", name + ".ts"), "utf8"));
const api = file("ai/src/api/anthropic-messages.ts");
const client = pinned(
  decl(api, "createClient"),
  "dccb6b6c7b43a695cf7980dadb6a5e84d8b888aeb63c4bfb0963aa0572360948",
);
const select = pinned(
  decl(api, "getAnthropicFederation"),
  "c827edcd8c914f7173e4a6334c215fce88c45b62757cac1edb78268b51860f75",
);
const ret = select.body.statements.at(-1).expression;
const keys = (n) => n.properties.map((p) => p.name.text);
assert.deepEqual(keys(ret), [
  "organization_id",
  "workspace_id",
  "authentication",
]);
const auth = ret.properties[2].initializer;
assert.deepEqual(keys(auth), [
  "type",
  "federation_rule_id",
  "service_account_id",
  "identity_token",
]);
assert.deepEqual(keys(auth.properties[3].initializer), ["source", "path"]);
const key = only(
  client,
  (n) => ts.isCallExpression(n) && n.expression.getText() === "JSON.stringify",
);
assert.equal(key.arguments[0].getText(), "[model.baseUrl, federation]");
const when = (node, part) =>
  only(
    node,
    (n) => ts.isIfStatement(n) && n.expression.getText().includes(part),
  ).expression;
const tc = sdkFile("lib/credentials/token-cache"),
  limits = sdkFile("lib/credentials/types");
const clientSdk = sdkFile("client");
const clone = decl(clientSdk, "withOptions");
assert.match(
  clone.getText(),
  /__auth: overridesAuth \? undefined : this\._authState/,
);
assert.match(client.getText(), /withOptions\(\{ defaultHeaders \}\)/);
const init = only(
  clientSdk,
  (n) =>
    ts.isConstructorDeclaration(n) &&
    n.getText().includes("this._authState = inherited"),
);
assert.match(
  init.getText(),
  /if \(inherited\)\s*\{\s*this\._authState = inherited/,
);
const code = [];
function project(name, args, expr, atoms) {
  let text = expr.getText();
  for (const [a, b] of Object.entries(atoms)) {
    assert.ok(text.includes(a), a);
    text = text.replace(a, b);
  }
  code.push(
    "function fc" + name + "(" + args + "): boolean { return " + text + "; }",
  );
}
project(
  "Replace",
  "differentKey: boolean, differentFetch: boolean",
  when(client, "federationClient?.key"),
  {
    "federationClient?.key !== key": "differentKey",
    "federationClient.fetch !== fetch": "differentFetch",
  },
);
const get = decl(tc, "getToken");
project("Required", "force: boolean, empty: boolean", when(get, "force ||"), {
  "cached == null": "empty",
});
for (const [suffix, constant] of [
  ["Fresh", "ADVISORY_REFRESH_THRESHOLD_IN_SECONDS"],
  ["ServeOld", "MANDATORY_REFRESH_THRESHOLD_IN_SECONDS"],
])
  project(suffix, "remaining: number", when(get, constant), {
    [constant]: decl(limits, constant).initializer.getText(),
  });
project(
  "Join",
  "pending: boolean, force: boolean",
  when(decl(tc, "refresh"), "pendingRefresh"),
  { "this.pendingRefresh": "pending" },
);
project(
  "Backoff",
  "elapsed: number",
  when(decl(tc, "backgroundRefresh"), "lastAdvisoryError"),
  {
    "nowAsSeconds() - this.lastAdvisoryError": "elapsed",
    ADVISORY_REFRESH_BACKOFF_IN_SECONDS: decl(
      limits,
      "ADVISORY_REFRESH_BACKOFF_IN_SECONDS",
    ).initializer.getText(),
  },
);
fs.writeFileSync(
  path.join(out, "PiFederationCacheProgram.ts"),
  code.join("\n") + "\n",
);
