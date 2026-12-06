const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const [compiler, pi, out] = process.argv.slice(2);
const { ts, decl, only, pinned, parse } =
  require("../lemmascript-catalog/source.cjs")(compiler);
const { file } = require("./source-fixture.cjs")(compiler, pi);
const sdk = require("./pi-transport-dependency.cjs")(pi, "@anthropic-ai/sdk");
const sdkTree = (name) =>
  parse(
    fs.readFileSync(
      path.join(sdk, "src/lib/credentials", name + ".ts"),
      "utf8",
    ),
  );
const api = file("ai/src/api/anthropic-messages.ts");
const gate = pinned(
  decl(api, "getAnthropicFederation"),
  "c827edcd8c914f7173e4a6334c215fce88c45b62757cac1edb78268b51860f75",
);
pinned(
  decl(api, "createClient"),
  "dccb6b6c7b43a695cf7980dadb6a5e84d8b888aeb63c4bfb0963aa0572360948",
);
pinned(
  decl(api, "hasRequestAuth"),
  "7a37ad7d5db50563819f5103853b770c54809cb44483b79fe99537a96459f6b3",
);
pinned(
  decl(api, "hasHeader"),
  "bfc7e1349d31c8b15e33f15731cf03520aa4c47565b50e16d4a0699698d467a8",
);
pinned(
  decl(file("ai/src/utils/provider-env.ts"), "getProviderEnvValue"),
  "739560521855d076e2d8f66f59111a8b97a0bf6a2894734f23fab64f57a6637c",
);
const stock = pinned(
  decl(file("ai/src/providers/anthropic.ts"), "anthropicProvider"),
  "90015c03800795c442954a4211e657fc47a229ba2be31a0e303edd99b4b2e37d",
);
const fields = file("ai/src/env-api-keys.ts");
const types = sdkTree("types");
const exchange = decl(sdkTree("oidc-federation"), "oidcFederationProvider");
const init = only(
  exchange,
  (n) => ts.isCallExpression(n) && n.expression.getText() === "config.fetch",
).arguments[1];
const prop = (obj, name) =>
  obj.properties.find((n) => n.name.getText() === name).initializer;
assert.equal(prop(init, "body").getText(), "JSON.stringify(body)");
assert.ok(!init.properties.some((n) => n.name.getText() === "redirect"));
const cap = only(
  exchange,
  (n) =>
    ts.isIfStatement(n) && n.expression.getText().startsWith("jwt.length >"),
).expression;
const missing = gate.body.statements.filter(ts.isIfStatement)[1].expression;
const code = [];
function emit(name, args, type, expr) {
  code.push(
    "function af" +
      name +
      "(" +
      args +
      "): " +
      type +
      " { return " +
      expr +
      "; }",
  );
}
emit(
  "Blocked",
  "provider: string, hasAuth: boolean",
  "boolean",
  gate.body.statements[0].expression
    .getText()
    .replace("model.provider", "provider")
    .replace("hasRequestAuth(apiKey, headers)", "hasAuth"),
);
const has = decl(api, "hasRequestAuth");
const authNames = [];
function headerCalls(n) {
  if (ts.isCallExpression(n) && n.expression.getText() === "hasHeader")
    authNames.push(n.arguments[1].text);
  ts.forEachChild(n, headerCalls);
}
headerCalls(has);
assert.equal(authNames.length, 3);
emit(
  "AuthHeader",
  "name: string",
  "boolean",
  authNames.map((name) => "name === " + JSON.stringify(name)).join(" || "),
);
emit(
  "Incomplete",
  "hasRule: boolean, hasOrg: boolean, hasPath: boolean",
  "boolean",
  missing
    .getText()
    .replace("federationRuleId", "hasRule")
    .replace("organizationId", "hasOrg")
    .replace("identityTokenFile", "hasPath"),
);
emit(
  "Oversize",
  "units: number",
  "boolean",
  cap.getText().replace("jwt.length", "units"),
);
const base = only(
  stock,
  (n) => ts.isPropertyAssignment(n) && n.name.getText() === "baseUrl",
).initializer.text;
const endpoint = decl(types, "TOKEN_ENDPOINT").initializer.text;
const url = new URL(endpoint, base);
for (const [name, value] of Object.entries({
  Base: base,
  Endpoint: endpoint,
  Scheme: url.protocol,
  Hostname: url.hostname,
  Port: url.port,
  Method: prop(init, "method").text,
  Grant: decl(types, "GRANT_TYPE_JWT_BEARER").initializer.text,
}))
  emit(name, "", "string", JSON.stringify(value));
for (const [name, id] of Object.entries({
  Rule: "FEDERATION_RULE_ID",
  Org: "ORGANIZATION_ID",
  File: "IDENTITY_TOKEN_FILE",
  Account: "SERVICE_ACCOUNT_ID",
  Workspace: "WORKSPACE_ID",
})) {
  const field = decl(fields, "ANTHROPIC_" + id + "_ENV").initializer.text;
  assert.ok(gate.getText().includes("ANTHROPIC_" + id + "_ENV"));
  emit(name, "", "string", JSON.stringify(field));
}
const body = decl(exchange, "body").initializer;
assert.deepEqual(
  body.properties.map((p) => [p.name.text, p.initializer.getText()]),
  [
    ["grant_type", "GRANT_TYPE_JWT_BEARER"],
    ["assertion", "jwt"],
    ["federation_rule_id", "config.federationRuleId"],
    ["organization_id", "config.organizationId"],
  ],
);
fs.writeFileSync(
  path.join(out, "PiFederationProgram.ts"),
  code.join("\n") + "\n",
);
