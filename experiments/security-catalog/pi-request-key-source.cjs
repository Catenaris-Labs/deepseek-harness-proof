const assert = require("node:assert/strict"),
  fs = require("node:fs"),
  path = require("node:path");
const [compiler, root, out] = process.argv.slice(2);
const { ts, decl, only, pinned } = require("../lemmascript-catalog/source.cjs")(
  compiler,
);
const { file } = require("./source-fixture.cjs")(compiler, root);
const src = (name, member, hash) =>
  pinned(decl(file(name + ".ts"), member), hash);
const resolve = src(
  "ai/src/auth/resolve",
  "resolveProviderAuthWithSignal",
  "bff8948b3ed2912a0c75b73746997abebdfe8104c25efc7557c6c44189136026",
);
const env = src(
  "ai/src/auth/resolve",
  "overlayEnvAuthContext",
  "a34ae9a59845b1981f0df9cbce65a79ba2f45ae50b2213e74ab87b2412d5c491",
);
const helper = src(
  "ai/src/auth/helpers",
  "envApiKeyAuth",
  "cae5dc80930ec8a18e77d0772a4758c02200f1f5da2d3b7c9cc1ac12dd6395cd",
);
const prep = src(
  "coding-agent/src/core/model-runtime",
  "prepareRequest",
  "61d6524b6e6c708421ff2b22e3d8d87070c3514a1dd6686ba859303779235def",
);
const client = src(
  "ai/src/api/openai-completions",
  "getClientApiKey",
  "4a09c2640a407aabe60d782ea8e9a342766965b71e1eea86733b108b916f6164",
);
const guard = resolve.body.statements.find((s) => ts.isIfStatement(s));
const props = only(
  prep,
  (n) =>
    ts.isPropertyAssignment(n) &&
    n.name.getText() === "apiKey" &&
    ts.isBinaryExpression(n.initializer),
);
function lower(node) {
  const atoms = {
    "overrides?.apiKey !== undefined": "present",
    "provider.auth.apiKey": "supportsKey",
  };
  if (Object.hasOwn(atoms, node.getText())) return atoms[node.getText()];
  assert.ok(
    ts.isBinaryExpression(node) &&
      node.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken,
  );
  return lower(node.left) + " && " + lower(node.right);
}
const fallback = only(
  env,
  (n) =>
    ts.isBinaryExpression(n) &&
    n.operatorToken.kind === ts.SyntaxKind.BarBarToken,
);
assert.equal(fallback.left.getText(), "env[name]");
assert.ok(ts.isAwaitExpression(fallback.right.expression));
assert.equal(
  props.initializer.operatorToken.kind,
  ts.SyntaxKind.QuestionQuestionToken,
);
assert.equal(props.initializer.left.getText(), "providerOptions.apiKey");
assert.equal(props.initializer.right.getText(), "resolution.auth.apiKey");
const nonempty = (n, expected) => {
  assert.equal(n.getText(), expected);
  return "value !== ''";
};
const credGuard = only(
  helper,
  (n) => ts.isIfStatement(n) && n.expression.getText() === "credential?.key",
);
const code = [
  "function rqExplicit(present: boolean, supportsKey: boolean): boolean { return " +
    lower(guard.expression) +
    "; }",
  "function rqUseEnv(value: string): boolean { return " +
    nonempty(fallback.left, "env[name]") +
    "; }",
  "function rqUseCredential(value: string): boolean { return " +
    nonempty(credGuard.expression, "credential?.key") +
    "; }",
  "function rqPrepared(present: boolean, supplied: string, resolved: string): string { return present ? supplied : resolved; }",
  "function rqClientKey(value: string): boolean { return " +
    nonempty(client.body.statements[0].expression, "apiKey") +
    "; }",
];
fs.writeFileSync(
  path.join(out, "PiRequestKeyProgram.ts"),
  code.join("\n") + "\n",
);
