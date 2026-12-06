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
// Pi constructs a fresh SDK request inside the outer retry loop.
const requestOptions = pinned(decl(api, "requestOptions"),
  "2fde52a9d42d9c2f459845b0ef33af33e7b991e60187f274327ffa578fd5501a");
pinned(decl(api, "send"), "9dd9690b121daa31db837e9c88a416e3ddca20c1d5ce29d6c9d0aad84c09292b");
const sdkBudget = requestOptions.initializer.properties.at(-1);
assert.equal(sdkBudget.name.getText(), "maxRetries");
code.push("function fcSdkBudget(): number { return " + sdkBudget.initializer.getText() + "; }");
const retry = file("ai/src/utils/provider-retry.ts");
pinned(decl(retry, "retryProviderRequest"), "b32322fab8c0cc827804f011e11f4d9abca503849135dba67e815a297834a4a1");
const policy = pinned(decl(retry, "isRetryableProviderError"),
  "9a8ce6cc95c734bcbea6cecd93e6fc74a04d840470ab8195c867d78a96c8bf7c");
// This projection starts with an HTTP error carrying a numeric response status.
// Absent/malformed retry headers are equivalent here (only two literals match).
const statements = policy.body.statements;
const statuses = statements.at(-1).expression.getText()
  .replaceAll("error.status", "status").replace('typeof status === "number" && ', "");
code.push("function fcHttpRetry(shouldRetry: string, status: number): boolean { " +
  statements.slice(1, 3).map(n => n.getText()).join(" ") + " return " + statuses + "; }");
const shouldRetry = only(clientSdk, n => ts.isMethodDeclaration(n) && n.name.getText() === "shouldRetry");
const reactive = shouldRetry.body.statements[1];
project("Invalidate401", "status: number, cache: boolean, used: boolean, marked: boolean",
  reactive.expression, {"response.status":"status", "this._authState.tokenCache":"cache",
    "flags.usedTokenCache":"used", "flags.didRefreshFor401":"marked"});
assert.deepEqual(reactive.thenStatement.statements.map(x => x.getText()), [
  "flags.didRefreshFor401 = true;", "this._authState.tokenCache.invalidate();", "return true;",
]);
const make = decl(clientSdk, "makeRequest").getText();
assert.match(make, /if \(retriesRemaining == null\)[^}]+_requestAuthFlags\.delete\(options\)/s);
assert.match(make, /const shouldRetry = await this.shouldRetry\(response, options\);\s*if \(retriesRemaining && shouldRetry\)/);
assert.match(decl(clientSdk, "authHeaders").getText(),
  /await this\._authState\.tokenCache\.getToken\(\);\s*this\._authFlags\(opts\)\.usedTokenCache = true/);
const flags = decl(clientSdk, "_authFlags").getText();
assert.match(flags, /flags = \{ usedTokenCache: false, didRefreshFor401: false \}/);
const betaMessages = sdkFile("resources/beta/messages/messages");
const post = only(betaMessages, n => ts.isCallExpression(n) &&
  n.expression.getText() === "this._client.post" && n.arguments[0]?.text === "/v1/messages?beta=true");
for (const [name,value] of [["Path", post.arguments[0].text], ["Verb", post.expression.name.text.toUpperCase()]]) {
  code.push("function fcMessages" + name + "(): string { return " + JSON.stringify(value) + "; }");
}
fs.writeFileSync(
  path.join(out, "PiFederationCacheProgram.ts"),
  code.join("\n") + "\n",
);
